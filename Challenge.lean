module

public import Mathlib

/-!
# Erdős Problem 977, factorial variant, from the abc conjecture

Erdős asked whether `P(n! + 1) / n → ∞`, where `P(m)` is the largest prime factor of `m`. The
repository formal-conjectures records this as `Erdos977.erdos_977.variants.factorial`, an open
problem. Murty and Wong (2002) showed that the abc conjecture implies it.

This file states that implication. The hypothesis of
`Erdos977.erdos_977.variants.factorial_of_abc` is the statement of formal-conjectures' `ABC.abc`,
and its conclusion is the statement of `Erdos977.erdos_977.variants.factorial`, both word for word.
`ABC.radical` is copied verbatim from formal-conjectures (`FormalConjectures/Wikipedia/ABC.lean`).

formal-conjectures defines `Nat.maxPrimeFac` in
`FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean`. Mathlib now has its own `Nat.maxPrimeFac`.
`Erdos977.maxPrimeFac_eq_formalConjectures` shows that the two definitions agree at every `n`.
-/

@[expose] public section

namespace ABC

/-- The radical of `n`: the product of the distinct primes dividing `n`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end ABC

namespace Erdos977

/-- Mathlib's `Nat.maxPrimeFac` agrees with the definition in formal-conjectures,
`if n = 1 then 1 else n.primeFactorsList.getLastI`, at every `n`. -/
theorem maxPrimeFac_eq_formalConjectures (n : ℕ) :
    Nat.maxPrimeFac n = if n = 1 then 1 else n.primeFactorsList.getLastI := by
  sorry

/-- **Erdős Problem 977, factorial variant, under abc.** If the abc conjecture holds, in the form
of formal-conjectures' `ABC.abc`, then the largest prime factor of `n! + 1` divided by `n` tends to
infinity. -/
theorem erdos_977.variants.factorial_of_abc
    (habc : ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite) :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n)
      Filter.atTop Filter.atTop := by
  sorry

end Erdos977
