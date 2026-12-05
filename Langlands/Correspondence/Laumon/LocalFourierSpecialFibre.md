# The strict special fibre of the local Fourier chart

The module `Langlands.Correspondence.Laumon.LocalFourierSpecialFibre` describes the strict special
fibre `T ×_k s̄'` of the local chart `localFourierChart k : T ×_k T' ⟶ T'` (module
`Langlands.Correspondence.Laumon.LocalFourier`). It is the union of two pieces:

- over the generic point `η` of the source trait `T`, the open `localFourierPuncturedSpecial`
  (module `Langlands.Correspondence.Laumon.LocalFourierComparison`), the strict special fibre of
  `η ×_k T' ⟶ T'`;
- over the closed point of `T`, the closed pair `localFourierStrictPoint k`.

So a cohomology sheaf on the special fibre vanishes once its pullbacks to the two pieces vanish.
The module also shows where the punctured special fibre goes in the global chart of each phase
(`LocalFourierPhase.globalChart`): to points over `𝔾_m` in the source projective line, and for
the phase `(∞,0')` into the affine part `A × A'` of the compactification `D × A'`. These are the
geometric inputs of the support statement in Laumon (1987), Proposition (2.4.2.2), printed
p. 163. The module supports `LocalFourierConcentrationReductionProof`.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

The two pieces:

- `localFourierSpecialToSource k`: the projection of the strict special fibre to the source trait
  `T`, through the special immersion and the strict-chart projection.
- `localFourierPuncturedSpecialToGeneric k`: the projection of the punctured special fibre to `η`.
- `isPullback_localFourierPuncturedSpecial`: the punctured special fibre is the base change of
  `η ⟶ T` along `localFourierSpecialToSource`.
- `strictResidueBase k`: the morphism `Spec (strictResidueRing k) ⟶ Spec k` of
  `strictResidueBaseHom`. `strictTraitSpecialPoint_comp_endTraitBase`: it is the special point of
  the strict target trait followed by the trait and its structure map.
- `isPullback_localFourierStrictPoint`: the closed pair is the base change of the closed point
  `endClosedPoint k` of `T` along `localFourierSpecialToSource`.
- `isCompl_range_localFourierStrictPoint_localFourierPuncturedSpecial`: the ranges of the closed
  pair and of the punctured special fibre are complementary.
- the instances `quasiCompact_localFourierPuncturedSpecial` and
  `isClosedImmersion_localFourierStrictPoint`.

Detection of cohomology sheaves:

- `homologyLeftDerivedUpperStarIso Λ i q`: the `q`-th cohomology sheaf of a derived pullback
  `L(i)^* M` is the pullback of the `q`-th cohomology sheaf of `M`.
- `isZero_upperStar_homology_of_isZero`: hence the pullback of the cohomology sheaf vanishes when
  the cohomology sheaf of the derived pullback does.
- `isZero_homology_of_localFourierSpecial k Λ M n h₁ h₂`: the `n`-th cohomology sheaf of a complex
  `M` on the strict special fibre of the local chart vanishes if those of its derived pullbacks
  to the punctured special fibre (`h₁`) and to the closed pair (`h₂`) vanish.

Support in the global charts:

- `localFourierGlobalSpecialMap k φ`: the map of strict special fibres induced by the map of charts
  `localFourierGlobalChartMap k φ`.
- `localFourierGlobalChartMap_comp_sourceLine`: the map of charts followed by the projection to the
  source projective line is the source coordinate `localFourierSource k ≫
  endTraitToProjectiveLine k φ.sourceEnd`.
- `puncturedEndToTrait_comp_endTraitToProjectiveLine_sourceEnd`: the generic point of the source
  trait of `φ` maps into `𝔾_m` (`gmOpen k`) inside the source projective line.
- `localFourierPuncturedSpecial_comp_sourceLine`, and its form
  `localFourierPuncturedSpecial_comp_sourceLine'` as an equation `g ≫ s = h ≫ t`: the punctured
  special fibre, mapped to the special fibre of the global chart and then to the source projective
  line, factors through `𝔾_m`.
- `isZero_leftDerivedUpperStar_of_comp_eq Λ g s t h hgs C hC`: if `g ≫ s = h ≫ t` with `t` an open
  immersion and `C` restricts to zero on the open `s⁻¹(t(T))`, then `L(g)^* C` is zero.
- `exists_localFourierPuncturedSpecial_comp_finiteAffine`: for the phase `(∞,0')` the image of the
  punctured special fibre in the special fibre of the finite chart, followed by the map to
  `D × A'`, factors through the open immersion `(fourierProjectionCompactification k).i` of
  `A × A'`.

## Proofs

**The pieces as base changes.** The punctured special fibre is the strict special fibre of the
chart restricted to `η ×_k T'`. Pasting the Cartesian squares of `isPullback_strictChartSpecialMap`,
`isPullback_strictChartMap` and the square defining `LocalFourierPhase.inclusion k .infinityZero`
as the pullback of `η ⟶ T` gives `isPullback_localFourierPuncturedSpecial`. For the closed pair,
the pasted squares of the strict special fibre over `Spec k` give a Cartesian square over
`endTraitBase k`, and `IsPullback.of_right` with the factorization
`rationalStrictChartPoint_i_projection` of the closed pair identifies its left part. The closed
point and the generic point of `T` have complementary ranges
(`isCompl_endClosedPoint_puncturedEndToTrait`), and the ranges of base changes are the preimages
(`range_base_of_isPullback`).

**Detection.** The derived pullback of module objects is the levelwise exact pullback
(`leftDerivedUpperStarIsoMapDerivedCategory`), so it commutes with the cohomology sheaves. A
sheaf whose pullbacks along a closed immersion and its complementary quasi-compact open vanish is
zero (`isZero_of_isZero_upperStar_of_isCompl`).

**Through `𝔾_m`.** The composite of the punctured special fibre with the special fibre map of the
global chart and the projection to the source projective line is computed by unfolding the strict
special fibre maps into pullback projections: it is the projection to `η` followed by the source
coordinate, by `localFourierGlobalChartMap_comp_sourceLine` and the pullback square of `η`. The
generic point of each end trait maps into `𝔾_m` by
`puncturedEndToTrait_comp_endTraitToProjectiveLine_zero` and `_infinity`.

**Vanishing through an open.** If `g ≫ s = h ≫ t`, every point of the source of `g` maps into
`s⁻¹(t(T))`, so `g` factors through the inclusion of this open (`IsOpenImmersion.lift`), and
`L(g)^* C` is the pullback of the restriction of `C`, which is zero.

**The affine part for `(∞,0')`.** For this phase the source projective line is that of the source
`A`, and `A × A' ⟶ D × A'` is the base change of the affine chart `A ⟶ D`
(`affineTraceChart_isPullback`, with `fourierPlaneIsoRelativeLine`). The factorization through
`𝔾_m ⊆ A` lifts the composite to `A × A'`.
