# Ratio coordinates along complex exponentials

Module `Langlands.AbelianScheme.ComplexRatioTangent`, namespace
`Langlands.AbelianScheme.ComplexProjectiveRatios`. It imports
`Langlands.AbelianScheme.ComplexProjectiveRatios`,
`Langlands.AbelianScheme.ComplexUniformizationComparison`,
`Langlands.AbelianScheme.ComplexExponentialProof`,
`Langlands.AlgebraicGeometry.ProjectiveSpace.Charts` and the module
`Langlands.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field`
(for the lemma `map_appTop_π_eq_awayToSection_algebraMap` on constants in the chart
algebra).

Let `X` be an abelian scheme over `Spec ℂ`, `e : X.X.left ⟶ ProjectiveSpace ℂ N` a
morphism over `Spec ℂ` (`he : e ≫ projectiveSpaceToSpec ℂ N = X.X.hom`), and
`ratioSystem e he` the ratio coordinates of `e` on the complex points (module
`ComplexProjectiveRatios`). For a complex exponential `E : ComplexExponential X` the
module shows that the ratio coordinates are holomorphic along `E.exp`, computes their
differentials at the origin, and proves that for a closed immersion these differentials
have no common nonzero kernel vector. This is the hypothesis on the differential that
the lower bound of `ProjectiveRatioDimension` needs. It also transfers the ratio
coordinates along homomorphisms of abelian schemes.

## Results

- `eq_zero_of_tangentValue_ratioSection` (for `IsClosedImmersion e`): let the identity
  point of `X` lie in `e ⁻¹ᵁ D₊(Xⱼ)`. A tangent vector `t : ComplexLie X` at the identity
  with `complexTangentValue X t _ hu (ratioSection e j i) = 0` for all `i` is zero.
- `eventually_exp_mem_chart`: if `E.exp x ∈ chart j`, then `E.exp w ∈ chart j` for all
  `w` near `x`.
- `ratio_exp_eventuallyEq`: near such an `x`, `w ↦ ratio j i (E.exp w)` agrees with the
  local value `w ↦ complexLocalValue X (E.exp w) (e ⁻¹ᵁ D₊(Xⱼ)) (ratioSection e j i)`.
- `analyticAt_ratio_exp`: `w ↦ ratio j i (E.exp w)` is analytic at every `x` with
  `E.exp x ∈ chart j`.
- `fderiv_ratio_exp`: if the identity lies in `e ⁻¹ᵁ D₊(Xⱼ)`, the derivative at `0` of
  `w ↦ ratio j i (E.exp w)` in the direction `v` is
  `complexTangentValue X (E.coordinates v) _ _ (ratioSection e j i)`.
- `eq_zero_of_fderiv_ratio_exp` (for `IsClosedImmersion e`): if the identity lies in
  `e ⁻¹ᵁ D₊(Xⱼ)` and `v` is killed by the derivatives at `0` of all
  `w ↦ ratio j i (E.exp w)`, then `v = 0`.
- Transfer along a homomorphism `J : Y ⟶ X` of abelian schemes over `Spec ℂ`:
  `hom_comp_toSpec` (`hom J ≫ e` is again a morphism over `Spec ℂ`),
  `pointImage_complexPointMap`, `coords_complexPointMap`, and
  - `ratio_complexPointMap`: the ratio coordinates of `complexPointMap J p` for `e` are
    the ratio coordinates of `p` for `hom J ≫ e`;
  - `mem_chart_complexPointMap`: `complexPointMap J p` lies in `chart j` for `e` iff `p`
    lies in `chart j` for `hom J ≫ e`.

## Proofs

`eq_zero_of_tangentValue_ratioSection`. Through `tangentSpaceAtPointDerivationEquiv` the
tangent vector is a `ℂ`-derivation `D` of the stalk of `X` at the identity into `ℂ`. Let
`φ` be the ring map from the chart algebra of `D₊(Xⱼ)` to that stalk given by
`Proj.awayToSection`, the pullback `e.app` and the germ. By hypothesis `D` kills the
images of the ratios `Xᵢ / Xⱼ`. `φ` maps constants of `ℂ` to constants, which follows
from `map_appTop_π_eq_awayToSection_algebraMap` and `he`. The ratios generate the chart
algebra over `ℂ` (`ProjSpace.adjoin_range_ratio`), so `D ∘ φ = 0` by induction on
`Algebra.adjoin` and the Leibniz rule. The chart `D₊(Xⱼ)` is affine, and for a closed
immersion `e.app` is surjective on the sections over affine opens (`app_surjective`).
Hence `D` kills the germs of all sections of `X` over the affine open `e ⁻¹ᵁ D₊(Xⱼ)`.
The stalk is a localization of these sections at the prime of the identity
(`IsAffineOpen.isLocalization_stalk`). Writing a germ as `a / b` and applying the Leibniz
rule to `b · (a / b) = a` shows that `D` vanishes on the whole stalk, because `b` has
nonzero value at the identity. Hence `t = 0`.

`eventually_exp_mem_chart` follows from continuity of `E.exp` (`E.quotient.continuous`)
and `isOpen_chart`, and `ratio_exp_eventuallyEq` from `ratio_eq_complexLocalValue`.
`analyticAt_ratio_exp` transfers the analyticity axiom `E.analyticAt` along this eventual
equality. `fderiv_ratio_exp` combines the eventual equality at `0` with
`ComplexExponential.fderiv_localValue_apply` (module `ComplexUniformizationComparison`),
which identifies the derivative of a local value at `0` with its algebraic tangent value.
`eq_zero_of_fderiv_ratio_exp` then follows from `eq_zero_of_tangentValue_ratioSection`
and injectivity of `E.coordinates`.

The transfer lemmas hold because `complexPointMap J p` is the point `p ≫ J`, so its image
in `ℙᴺ` is the point `p ≫ (hom J ≫ e)`, by associativity of composition.

## Provenance (derived)

The statements are internal to the Library. Mathematically, a closed immersion
`X → ℙᴺ` is an immersion, so at a point of the chart `xⱼ ≠ 0` the affine coordinates
`xᵢ / xⱼ` give an injective tangent map. Composed with the exponential, whose
differential at `0` is the coordinate isomorphism `E.coordinates`, this gives holomorphic
coordinates along `exp` with injective differential. The module proves this through
derivations of the local ring at the identity.
