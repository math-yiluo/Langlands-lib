# Smooth one-parameter subgroups of a real Lie group

Module `Langlands.Geometry.Manifold.OneParameterSubgroupExistence`, namespace
`Langlands.Geometry.Manifold`. The main result is `exists_oneParameterSubgroup_hasDerivAt`.
Let `G` be a real Lie group (`LieGroup 𝓘(ℝ, E) ∞ G`) modelled on a complete real normed space
`E`, and let `v : E`. Then there is a map `γ : ℝ → G` that is `C^∞`
(`ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ`), satisfies `γ (s + t) = γ s * γ t` for all real `s`, `t`, and
has velocity `v` at `0` in the chart at the identity:
`HasDerivAt (extChartAt 𝓘(ℝ, E) 1 ∘ γ) v 0`.

So every tangent vector at the identity is the initial velocity of a smooth one-parameter
subgroup. This is the classical existence of the exponential map of a Lie group. The curve `γ` is
the integral curve through `1` of the left-invariant vector field of `v`. That this curve is
defined on all of `ℝ` is the completeness of left-invariant vector fields, which follows from the
uniform time lemma (Lee, *Introduction to Smooth Manifolds*, 2nd edition, 2012, Lemma 9.15).

## Declarations

The ODE regularity results hold for any real normed space `E`. The other results are for a group
`G` with a topology, a charted space structure on `E` and `LieGroup 𝓘(ℝ, E) ∞ G`.

- `contDiffAt_nat_of_eventually_hasDerivAt`, `contDiffAt_infty_of_eventually_hasDerivAt`:
  regularity of solutions of an autonomous ODE. Suppose `x : ℝ → E` satisfies
  `x' (t) = F (x t)` for all `t` near `t₀`, and `F : E → E` is `C^n` (resp. `C^∞`) at `x t₀`.
  Then `x` is `C^n` (resp. `C^∞`) at `t₀`. The proof is induction on `n`: if `x` is `C^k`, then
  `t ↦ F (x t)` is `C^k`, so `x`, whose derivative it is, is `C^(k+1)`.
- `t2Space_of_lieGroup`: such a `G` is Hausdorff. `ChartedSpace.t1Space` makes `G` a `T1`
  space, `topologicalGroup_of_lieGroup` makes it a topological group, and a `T1` topological
  group is Hausdorff. The integral-curve results of Mathlib assume `T2Space`, which the Lie group
  structure alone does not supply as an instance.
- `contMDiff_mulInvariantVectorField_infty`: the left-invariant vector field
  `mulInvariantVectorField v` is `C^∞` as a section of the tangent bundle. Mathlib's
  `contMDiff_mulInvariantVectorField` gives a finite order only. The proof is adapted from
  that of Mathlib: the field is the composite of `g ↦ ((g, 1), (0, v))`, which is `C^∞` into
  `TG × TG`, of the identification of `TG × TG` with `T(G × G)`, and of the tangent map of
  multiplication, which is `C^∞` because multiplication is. The Lean file's header retains the
  copyright and license notice of the Mathlib source and states the modification.
- `mfderiv_mul_left_mulInvariantVectorField`: the derivative of left translation by `g`, at
  `h`, sends `mulInvariantVectorField v h` to `mulInvariantVectorField v (g * h)`. This is the
  chain rule for `x ↦ g * h * x = g * (h * x)`.
- `mulInvariantVectorField_one`: the field takes the value `v` at `1`.
- `isMIntegralCurveOn_mul_left`, `isMIntegralCurve_mul_left`: a left translate `t ↦ g * γ t` of
  an integral curve `γ` of `mulInvariantVectorField v` (on a set of times, or on all of `ℝ`) is
  again an integral curve of the same field.
- `exists_isMIntegralCurve_mulInvariantVectorField` (`E` complete): there is a global integral
  curve `γ` of `mulInvariantVectorField v` with `γ 0 = 1`. Mathlib's local existence theorem
  `exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless` at `1` gives a curve `γ₀` defined on
  some interval `(-ε, ε)`. Its left translates `t ↦ x * γ₀ t` are integral curves through every
  point `x` on the same interval. Mathlib's uniform time lemma
  `exists_isMIntegralCurve_of_isMIntegralCurveOn` (Lee, Lemma 9.15) then gives a global curve.
- `map_add_of_isMIntegralCurve_mulInvariant`: such a global integral curve `γ` with `γ 0 = 1`
  satisfies `γ (s + t) = γ s * γ t`. Both `t ↦ γ (t + s)` and `t ↦ γ s * γ t` are integral
  curves of the field with value `γ s` at `0`, so they agree by the uniqueness theorem
  `isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless`, which needs `T2Space G`.
- `hasDerivAt_extChartAt_comp_of_isMIntegralCurve_mulInvariant`: in the chart at `1`, the
  velocity of such a curve at `0` is `v`.
- `contMDiff_of_isMIntegralCurve_mulInvariant`: such a curve is `C^∞`. In the chart `φ` at `1`,
  the curve `φ ∘ γ` solves `y' = F (y)` near `0`. Here `F (y)` is the field at `φ⁻¹ y`, written
  in the chart at `1` through `tangentCoordChange`. Since the field is `C^∞` as a section,
  `contMDiffAt_iff` makes `F` a `C^∞` map near `φ 1`. The ODE regularity result makes `φ ∘ γ`
  `C^∞` at `0`, so `γ` is `C^∞` at `0`. At any other time `t₀`, the identity
  `γ t = γ t₀ * γ (t - t₀)` and the smoothness of multiplication give smoothness at `t₀`.
- `exists_oneParameterSubgroup_hasDerivAt` (`E` complete): the main result above. It collects
  the four preceding results for the global integral curve through `1`.

The file sets `backward.isDefEq.respectTransparency false`, as Mathlib does for its lemmas on
`mulInvariantVectorField` in `Mathlib.Geometry.Manifold.GroupLieAlgebra`. Tangent spaces
`TangentSpace 𝓘(ℝ, E) g` at different points are all definitionally `E`, and the option lets
elaboration use this.

## Sources

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd edition, Graduate Texts in Mathematics 218,
  Springer, 2012, Lemma 9.15 (uniform time lemma). This locator is the one cited in the Mathlib
  module `Mathlib.Geometry.Manifold.IntegralCurve.UniformTime`, whose
  `exists_isMIntegralCurve_of_isMIntegralCurveOn` is used here; the book itself was not
  consulted.
- The integral-curve existence, uniqueness and uniform time results are those of Mathlib's
  `Mathlib.Geometry.Manifold.IntegralCurve` modules. The ODE regularity argument is the standard
  bootstrap and is proved here directly.
- The proof of `contMDiff_mulInvariantVectorField_infty` is adapted from the proof of
  `contMDiff_mulInvariantVectorField` in `Mathlib/Geometry/Manifold/GroupLieAlgebra.lean` of
  Mathlib, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. That file is Copyright (c) 2024
  Sébastien Gouëzel and is released under the Apache License, Version 2.0, a copy of which is
  at `licenses/Mathlib/LICENSE`.
