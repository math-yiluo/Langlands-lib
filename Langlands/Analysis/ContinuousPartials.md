# Differentiability from continuous partial derivatives

Module: `Langlands.Analysis.ContinuousPartials`.

Two standard facts of calculus on `ℝᵈ` (here `Fin d → ℝ`) with values in a real normed
space `F`, in the form used for matrix coefficients of representations along a product of
one-parameter subgroups (`Langlands.Representation.RealReductive.KFiniteAnalytic`).

- `hasFDerivAt_of_hasDerivAt_update`: if `g : (Fin d → ℝ) → F` has, at every point `s` and in
  every coordinate `j`, the partial derivative `D j s` (a derivative of
  `t ↦ g (Function.update s j t)` at `s j`), and every `D j` is continuous, then `g` has the
  Fréchet derivative `h ↦ ∑ⱼ hⱼ • D j s` at every `s`. This is the classical criterion that
  continuous partial derivatives give a (continuous) total derivative; see for instance
  Rudin, *Principles of Mathematical Analysis*, 3rd ed. (1976), Theorem 9.21.
- `contDiff_of_hasDerivAt_update`: let `g i` (`i : ι`) be continuous functions on `ℝᵈ` whose
  partial derivatives are linear combinations of members of the family,
  `∂ⱼ (g i) s = ∑ₐ c j a s • g (σ i a) s` (as derivatives of `t ↦ g i (update s j t)` at
  `s j`, at every `s`), with smooth real-valued coefficients `c j a` and a finite index set
  `A`. Then every `g i` is `C^∞`.

## Proof

`hasFDerivAt_of_hasDerivAt_update` is proved by induction on `d`. For `d + 1` coordinates
the function is written as `(t, s') ↦ g (Fin.cons t s')` on `ℝ × ℝᵈ`. The first partial
derivative is given by hypothesis and the derivative in `s'` by the induction hypothesis;
both are continuous in `(t, s')`, so Mathlib's `hasStrictFDerivAt_uncurry_coprod` gives the
derivative of the uncurried function, and composing with the linear isomorphism
`s ↦ (s 0, Fin.tail s)` gives the claim.

`contDiff_of_hasDerivAt_update` shows by induction on `n` that every `g i` is `Cⁿ`. For the step,
the candidate derivative `s ↦ ∑ⱼ proj j ⬝ (∑ₐ c j a s • g (σ i a) s)` is `Cⁿ` by the induction
hypothesis, and the first lemma shows it is the derivative of `g i` (its components are
continuous because the `g` are continuous and the `c` are smooth). Then
`contDiff_succ_iff_hasFDerivAt` applies.
