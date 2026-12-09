# Local frames and monomial sections of the twists of relative projective space

This module sets up the algebraic side of the comparison for the twists `𝒪(D)` of projective
space: the frame `X i ^ D` of `𝒪(D)` on the standard chart `D₊(X i)` of the integral model
`ℙⁿ_ℤ`, the global monomial sections `X^α`, their coordinates `X^α / X i ^ D` in the chart
frame, and the transport of all of this along a morphism `f : S ⟶ ℙⁿ_ℤ` by inverse image of
modules.

## Frames under inverse image

In the namespace `Langlands.Cohomology.ArtinComparison.LocalFrame`, for a morphism of schemes
`f : X ⟶ Y`, a module `M` on `Y` and a frame `b : free ι ≅ M.over U`:

- `pullbackFrame f b` is the frame of `f^* M` over `f⁻¹ U` obtained from
  `pullbackFreeOverIso` (module `AnalyticFrameTransport`) along the ring map of `f`.
- `unit_frameBasis_pullback`: the unit `M ⟶ f_* f^* M` of the inverse-image adjunction sends the
  basis sections of `b` over `V ≤ U` to the basis sections of `pullbackFrame f b` over `f⁻¹ V`.
  The proof is `pullbackFreeOverIso_ι_apply` with the identity comparison.
- `unit_frameBasis_pullback_repr`: coordinates in the transported frame of the image of a
  section `x` under the unit are the images `f.app V` of the coordinates of `x`. This is
  `basis_repr_semilinear` (module `AnalyticFrameCoordinates`) for the semilinear map given by the
  unit.

## The integral model and its charts

The remaining declarations live in `Langlands.Cohomology.ArtinComparison.TwistFrames`.

- `𝒜 n` is the grading by total degree of `ℤ[X₀, …, Xₙ]` (coefficients `ULift ℤ`, universe
  zero), the grading of the Library's integral model `projectiveSpaceAtUniverse n`.
- `twistIndex D` is the integer `D · 1`. `integralTwist n D` is `twistingSheaf (𝒜 n) (twistIndex D)`,
  the degree-`D` twisting sheaf of `ℙⁿ_ℤ`. The index is written `D · 1` so that the
  trivialization of `twistingSheaf 𝒜 (D · 1)` on `D₊(f)` for `f` of degree one in
  `Stacks.AlgebraicGeometry.ProjTrivialization` applies verbatim.
- `chartOpen n i` is the standard open `D₊(X i)` and `chartSection n D i` is the section
  `X i ^ D` of `integralTwist n D` over it.
- `chartSection_bijective` identifies `c ↦ c • (X i ^ D)|_W` with the trivializing map
  `ProjTrivialization.trivializingHom`, which is bijective by
  `ProjTrivialization.bijective_trivializingHom`. `chartFrame n D i` is the resulting frame
  (`LocalFrame.ofSections`), and `frameBasis_chartFrame` states that its basis section over
  `W ≤ D₊(X i)` is the restriction of `X i ^ D`.

## Monomials

- `Exponent n D` is the type of exponent vectors `α` with `α₀ + ⋯ + αₙ = D`
  (`Finset.Nat.antidiagonalTuple (n + 1) D`), and `monomial n α = ∏ⱼ Xⱼ ^ αⱼ`
  (`monomial_mem`: it has degree `D`).
- `monomialSection n D α` is the global section `X^α` of the twist, given on every point by the
  fraction `X^α / 1` of degree zero in the twisted grading (`monomial_mem_twist`).
- `chartCoord n D i α` is the regular function `X^α / X i ^ D` on `D₊(X i)`
  (`Proj.awayToSection` of the element `HomogeneousLocalization.Away.mk` of degree zero).
- `restrict_monomialSection`: on `W ≤ D₊(X i)`, the restriction of `X^α` equals
  `(X^α / X i ^ D)|_W • (X i ^ D)|_W`. The proof compares the two sections pointwise as
  fractions in the localizations (`Localization.mk_eq_mk_iff`).
- `chartFrame_repr_monomial`: hence the coordinate of `X^α` in the chart frame is
  `X^α / X i ^ D`.
- `diagExponent n D i` is the exponent `D · eᵢ` of `X i ^ D` (`monomial_diagExponent`),
  `chartCoord_diagExponent` states that its chart coordinate is `1`, and
  `restrict_monomialSection_diag` that the restriction of the monomial section `X i ^ D` to
  `W ≤ D₊(X i)` is the chart frame.

## Inverse images along a morphism to the integral model

For `f : S ⟶ ℙⁿ_ℤ`:

- `pullbackSection n D f x` is the image of a section `x` of `integralTwist n D` over `W` under
  the unit of the inverse-image adjunction, a section of `f^* 𝒪(D)` over `f⁻¹ W`;
  `pullbackSection_restrict` is its compatibility with restriction (naturality of the unit).
- `pullback_chartFrame_repr_monomial`: over `f⁻¹ W` with `W ≤ D₊(X i)`, the coordinate of the
  inverse image of `X^α` in the inverse image of the chart frame is `f.app W` of the restricted
  chart function `X^α / X i ^ D`. This combines `unit_frameBasis_pullback_repr` with
  `chartFrame_repr_monomial`.
- `pullback_monomialSection_diag`: the inverse image of the frame `X i ^ D` is the inverse image
  of the monomial section `X i ^ D`.
