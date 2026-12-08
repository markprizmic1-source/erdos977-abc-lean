module

public import Mathlib

/-!
# Erdős Problem 977, factorial variant, from the abc conjecture: proof development

See `Challenge.lean` for the statements. With `P(m)` the largest prime factor of `m`, the abc
conjecture with exponent `1 + 1/2` gives `n! + 1 ≤ K · rad(n! (n! + 1))^(3/2)`. Every prime factor of
`n! (n! + 1)` is at most `n + P(n! + 1)`, so the radical is at most the primorial of
`n + P(n! + 1)`, hence at most `4^(n + P(n! + 1))`. This gives `n! < K² · 64^(n + P(n! + 1))`, which
is false for large `n` if `P(n! + 1) ≤ C n`.

`ABC.radical` is copied verbatim from formal-conjectures (`FormalConjectures/Wikipedia/ABC.lean`).
-/

@[expose] public section

namespace ABC

/-- The radical of `n`: the product of the distinct primes dividing `n`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end ABC

namespace Erdos977

open Nat Filter

lemma maxPrimeFac_eq_fc (n : ℕ) :
    Nat.maxPrimeFac n = if n = 1 then 1 else n.primeFactorsList.getLastI := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [Nat.maxPrimeFac]
    rfl
  · have hne : n.primeFactorsList ≠ [] := by simp; omega
    have h1 : n ≠ 1 := by omega
    simp only [Nat.maxPrimeFac, h1, ite_false, List.getLastI_eq_getLast?_getD,
      List.getLast?_eq_getLast_of_ne_nil hne, List.getLastD_eq_getLast?, Option.getD_some]

lemma radical_pos (n : ℕ) : 0 < ABC.radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- If every prime factor of `m` divides `M > 0`, then `rad m ≤ M`. -/
lemma radical_le_of_primes_dvd {m M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ M) : ABC.radical m ≤ M := by
  have hsub : m.primeFactors ⊆ M.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hM.ne'⟩
  have hdvd : ABC.radical m ∣ M := by
    unfold ABC.radical
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd M)
  exact Nat.le_of_dvd hM hdvd

lemma coprime_triple {a b : ℕ} (h : a.Coprime b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr h
  have hbc : b.Coprime (a + b) := by
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr h.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst hx <;> subst hy <;>
    first
    | exact absurd rfl hxy
    | exact h
    | exact h.symm
    | exact hac
    | exact hac.symm
    | exact hbc
    | exact hbc.symm

/-- The abc conjecture with `ε = 1/2`, in the form `c ≤ K rad(abc)^(3/2)` for every coprime
`a + b = c`. -/
lemma ineq_of_abc
    (habc : ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ K * (ABC.radical (a * b * c) : ℝ) ^ ((3 : ℝ) / 2) := by
  have hfin := habc (1 / 2) (by norm_num)
  set S := {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + (1 / 2 : ℝ)) < c} with hS
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ t ∈ S, t.2.2 ≤ M :=
    ⟨hfin.toFinset.sup (fun t => t.2.2), fun t ht =>
      Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) (hfin.mem_toFinset.mpr ht)⟩
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨M + 1, by linarith, fun a b c ha hb hab hsum => ?_⟩
  have hc : 0 < c := by omega
  have hrad1 : (1 : ℝ) ≤ (ABC.radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
  have hpow1 : (1 : ℝ) ≤ (ABC.radical (a * b * c) : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow hrad1 (by norm_num)
  by_cases hmem : (a, b, c) ∈ S
  · have hcM : (c : ℝ) ≤ M := by exact_mod_cast hM _ hmem
    nlinarith
  · have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
      subst hsum
      exact coprime_triple hab
    have hnot : ¬ ((ABC.radical (a * b * c) : ℝ) ^ (1 + (1 / 2 : ℝ)) < c) :=
      fun hlt => hmem ⟨ha, hb, hc, hpair, hsum, hlt⟩
    have hle : (c : ℝ) ≤ (ABC.radical (a * b * c) : ℝ) ^ ((3 : ℝ) / 2) := by
      have e : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
      rw [e] at hnot
      exact le_of_not_gt hnot
    nlinarith

/-- With `P = P(n! + 1)`: `n! < K² · 64^(n + P)`. -/
lemma factorial_lt (K : ℝ) (hK : 1 ≤ K)
    (hab : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ K * (ABC.radical (a * b * c) : ℝ) ^ ((3 : ℝ) / 2)) (n : ℕ) :
    ((n ! : ℕ) : ℝ) < K ^ 2 * 64 ^ (n + Nat.maxPrimeFac (n ! + 1)) := by
  set P := Nat.maxPrimeFac (n ! + 1) with hP
  have hY : 0 < n ! + 1 := by positivity
  have key := hab 1 (n !) (n ! + 1) one_pos (Nat.factorial_pos n) (Nat.coprime_one_left _)
    (by ring)
  have hrad : ABC.radical (1 * n ! * (n ! + 1)) ≤ primorial (n + P) := by
    apply radical_le_of_primes_dvd (primorial_pos _)
    intro p hp hdvd
    rw [one_mul] at hdvd
    apply (hp.dvd_primorial_iff).2
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · exact ((hp.dvd_factorial).1 h1).trans (Nat.le_add_right n P)
    · exact (Nat.le_maxPrimeFac hY.ne' hp h1).trans (Nat.le_add_left P n)
  have hradR : (ABC.radical (1 * n ! * (n ! + 1)) : ℝ) ≤ 4 ^ (n + P) := by
    have := hrad.trans (primorial_le_four_pow (n + P))
    exact_mod_cast this
  set R : ℝ := (ABC.radical (1 * n ! * (n ! + 1)) : ℝ) with hR
  set Y : ℝ := ((n ! + 1 : ℕ) : ℝ) with hYdef
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hY1 : 1 ≤ Y := by rw [hYdef]; exact_mod_cast hY
  have hkey : Y ≤ K * R ^ ((3 : ℝ) / 2) := key
  have h2 : Y ^ 2 ≤ (K * R ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) hkey 2
  have h3 : (R ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = R ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, ← Real.rpow_natCast]
    norm_num
  have hR3 : R ^ 3 ≤ ((4 : ℝ) ^ (n + P)) ^ 3 := pow_le_pow_left₀ hR0 hradR 3
  have h64 : ((4 : ℝ) ^ (n + P)) ^ 3 = 64 ^ (n + P) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hY2 : Y ^ 2 ≤ K ^ 2 * 64 ^ (n + P) := by
    have e : (K * R ^ ((3 : ℝ) / 2)) ^ 2 = K ^ 2 * R ^ 3 := by rw [mul_pow, h3]
    rw [e] at h2
    calc Y ^ 2 ≤ K ^ 2 * R ^ 3 := h2
      _ ≤ K ^ 2 * ((4 : ℝ) ^ (n + P)) ^ 3 :=
          mul_le_mul_of_nonneg_left hR3 (by positivity)
      _ = K ^ 2 * 64 ^ (n + P) := by rw [h64]
  have hYY : Y ≤ Y ^ 2 := by nlinarith
  have hlt : ((n ! : ℕ) : ℝ) < Y := by rw [hYdef]; push_cast; linarith
  linarith

theorem factorial_of_abc_core
    (habc : ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite) :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by
  obtain ⟨K, hK1, hab⟩ := ineq_of_abc habc
  rw [tendsto_atTop]
  intro b
  set C : ℕ := ⌈b⌉₊ with hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (FloorSemiring.eventually_mul_pow_lt_factorial_sub (K ^ 2) ((64 : ℝ) ^ (C + 1)) 0)
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hfact := hN n (by omega)
  simp only [Nat.sub_zero] at hfact
  have hmain := factorial_lt K hK1 hab n
  set P := Nat.maxPrimeFac (n ! + 1) with hP
  have hPC : C * n < P := by
    by_contra hle
    push Not at hle
    have hexp : n + P ≤ (C + 1) * n := by nlinarith
    have hpow : (64 : ℝ) ^ (n + P) ≤ ((64 : ℝ) ^ (C + 1)) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hexp
    have : ((n ! : ℕ) : ℝ) < K ^ 2 * ((64 : ℝ) ^ (C + 1)) ^ n :=
      hmain.trans_le (mul_le_mul_of_nonneg_left hpow (by positivity))
    linarith
  have hPCR : (C : ℝ) * n < P := by exact_mod_cast hPC
  have hbC : b ≤ C := Nat.le_ceil b
  have : (C : ℝ) < (P : ℝ) / n := by rw [lt_div_iff₀ hnR]; linarith
  show b ≤ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n
  have hfac : n.factorial = n ! := rfl
  rw [hfac, ← hP]
  linarith

end Erdos977
