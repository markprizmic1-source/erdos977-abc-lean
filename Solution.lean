module

public import Erdos977ABC

/-!
# Proofs of the statements in `Challenge.lean`

The proofs are in `Erdos977ABC/Basic.lean`.
-/

@[expose] public section

namespace Erdos977

theorem maxPrimeFac_eq_formalConjectures (n : ℕ) :
    Nat.maxPrimeFac n = if n = 1 then 1 else n.primeFactorsList.getLastI :=
  maxPrimeFac_eq_fc n

theorem erdos_977.variants.factorial_of_abc
    (habc : ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite) :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n)
      Filter.atTop Filter.atTop :=
  factorial_of_abc_core habc

end Erdos977
