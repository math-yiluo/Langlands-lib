# The direct-image comparison on the twists of complex projective space

This module proves `ProjectiveSpaceTwistComparisonStatement` (module
`ProjectiveSpaceTwistComparison`) as the theorem
`Langlands.Cohomology.ArtinComparison.projectiveSpaceTwistComparison`.

Let `Y` be a reduced complex scheme locally of finite type, `π : ℙⁿ_Y ⟶ Y` the projection and
`d ≥ 0`. The statement asserts that the component of `complexModuleDirectImageComparison π`
at the `d`-th tensor power of the twisting sheaf `𝒪(1)` of `ℙⁿ_Y` is an isomorphism, that is,
`(π_* 𝒪(d))ᵃⁿ ⟶ πᵃⁿ_* (𝒪(d)ᵃⁿ)` is invertible. The statement also assumes `Y` affine; the proof
does not use this hypothesis.

Over an open `V` of `Y(ℂ)` both sides are the forms of degree `d` in the homogeneous coordinates
with holomorphic coefficients on `V`: the source because `π_* 𝒪(d)` is free on the monomials
(`ProjectiveSpaceTwistAlgebraicFrame`), the target by the fibrewise Liouville argument
(`ProjectiveSpaceTwistCoordinates`). The comparison map sends the one description to the other.
The statement is the degree-zero, nonnegative-twist case of SGA 1, Exposé XII, Théorème 4.2
(the relative comparison for the canonical map (4.1.1)), whose absolute counterpart for the twists
is Serre, *Géométrie algébrique et géométrie analytique*, n° 13, Lemme 5. Those sources pass from
the structure sheaf to the twists by a hyperplane induction with the five lemma; the proof here
computes the sections of the twists directly by a fibrewise growth bound, Cauchy estimates and
interpolation on a finite grid (`ProjectiveSpaceFibreGrowth`).

## A criterion for isomorphisms

`isIso_of_bijective`: a morphism of sheaves of modules on a topological space that is bijective
on the sections over every open is an isomorphism. The bijections assemble into an isomorphism of
presheaves of modules (`PresheafOfModules.isoMk`), and the forgetful functor from sheaves is fully
faithful.

## The algebraic frame

The declarations below live in `Langlands.Cohomology.ArtinComparison.TwistFrames`.

- `twistDirect n D Y` is the direct image `π_* 𝒪(D)` of `twistX n D Y`, and
  `monomialDirect n D Y α` the monomial `X^α` as a global section of it
  (`monomialDirect_restrict`: its restriction to `U` is `monomialOver n D Y α U`).
- `twistDirect_bijective`: for every open `U` of `Y`, the map `c ↦ ∑_α c_α X^α|_U` from families of
  regular functions on `U` is bijective. This is `algCombination_bijective`.
- `twistFrame n D Y` is the resulting global frame of `π_* 𝒪(D)` (`LocalFrame.ofSections`), and
  `twistAnFrame n D Y` its analytification (`LocalFrame.analyticFrame`), a frame of
  `(π_* 𝒪(D))ᵃⁿ` over all of `Y(ℂ)`.

## The comparison map on the frame

- `twistComparison n D Y` is the component of `complexModuleDirectImageComparison π` at
  `twistX n D Y`.
- `twistComparison_unit`: for a section `s` of `π_* 𝒪(D)` over `U`, the comparison map sends the
  analytification of `s` to the restriction of the analytification of `s`, viewed as a section of
  `𝒪(D)` over `π⁻¹ U`, to the complex points over `U`. The comparison is the inverse mate of
  `complexModuleDirectImageSquareIso π` (`complexModuleDirectImageComparison_eq_mate`), so this is
  Mathlib's `unit_mateEquiv_symm` evaluated on sections. On sections the square isomorphism is a
  restriction (`complexModuleDirectImageSquareIso_hom_app_val_app`).
- `twistComparison_frameBasis`: the comparison map sends the basis section `X^α` of `twistAnFrame`
  over `V` to the holomorphic monomial section `monomialOn n D Y α` over the complex points
  above `V`. The basis section over `V` is the restriction of the analytification of the global
  section `X^α` (`LocalFrame.frameBasis_restrict`, `LocalFrame.unit_frameBasis`,
  `LocalFrame.frameBasis_ofSections`). The comparison map commutes with restriction, and
  `twistComparison_unit` and `restrict_unit_monomialOver` compute its value on the global section.
- `monomialCombination_sub`, `monomialCombination_bijective`: `a ↦ ∑_α a_α X^α` is a bijection from
  families of holomorphic functions on `V` onto the holomorphic sections of `𝒪(D)ᵃⁿ` over the
  complex points above `V` (`eq_zero_of_monomialCombination_eq_zero`,
  `exists_eq_monomialCombination`).
- `twistComparison_bijective`: over every open `V` of `Y(ℂ)`, the comparison map is the composite
  of the coordinate isomorphism of the basis `twistAnFrame` over `V` with `monomialCombination`.
  It is linear, and `twistComparison_frameBasis` gives its values on the basis. So it is
  bijective.
- `isIso_twistComparison`: by `isIso_of_bijective`, the component at `twistX n D Y` is an
  isomorphism.

## The theorem

`projectiveSpaceTwistComparison`: the module of the statement,
`tensorPowModule (projectiveSpaceOver n Y.left) (projectiveSpaceTwistingSheaf n Y.left) d`, is
isomorphic to `twistX n d Y`. The isomorphism is
`ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso`, followed by the inverse image of the
equality `twistingSheaf (𝒜 n) d = twistingSheaf (𝒜 n) (d · 1)`. The comparison is a natural
transformation, so its component at the module of the statement is conjugate to its component at
`twistX n d Y`, which is invertible (`IsIso.of_isIso_fac_right`).
