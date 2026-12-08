# Erdős Problem 977, factorial variant, from the abc conjecture (Lean 4, Palomar layout)

This repository holds a self-contained Lean project in the layout of the [Palomar registry](https://palomar-registry.org/), with Lean v4.36.0 and Mathlib v4.36.0. The same package is on the `palomar-erdos977-abc` branch of [markprizmic1-source/oeis-conjecture-proofs](https://github.com/markprizmic1-source/oeis-conjecture-proofs/tree/palomar-erdos977-abc), with the author's other work on that repository's `main` branch.

- [Challenge.lean](Challenge.lean) states `Erdos977.erdos_977.variants.factorial_of_abc`. Its hypothesis is formal-conjectures' `ABC.abc` and its conclusion is formal-conjectures' `Erdos977.erdos_977.variants.factorial` (P(n! + 1)/n → ∞), both word for word. It also states `Erdos977.maxPrimeFac_eq_formalConjectures`: Mathlib's `Nat.maxPrimeFac` agrees with the formal-conjectures definition.
- [Solution.lean](Solution.lean) proves both from [Erdos977ABC/Basic.lean](Erdos977ABC/Basic.lean).
- [comparator.json](comparator.json) names the declarations that must match. [formalization.yaml](formalization.yaml) holds the metadata. [LICENSE](LICENSE) is MIT.

Proof: abc with exponent 3/2 applied to 1 + n! = n! + 1 gives n! + 1 ≤ K·rad(n!(n! + 1))^(3/2). The radical is at most the primorial of n + P(n! + 1), which is at most 4^(n + P(n! + 1)). So n! < K²·64^(n + P(n! + 1)), which fails for large n if P(n! + 1) ≤ C·n. Murty and Wong (2002) proved the stronger P(n! + 1) > (1 + o(1)) n log n under abc.

This is a conditional result: the abc conjecture is an explicit hypothesis.

To check it:

```text
lake exe cache get
lake build
```
