# Rational comparison for direct-image cohomology

The theorem `rationalPushforwardComparisonStatement` proves
`LambdaAdicRealization.RationalPushforwardComparisonStatement` from
`Langlands.Geometry.LambdaAdicProperComparisonReduction`. Let `Ω` be separably closed of
positive characteristic different from `ℓ` and let `P` be a coefficient presentation with
integral stage `𝒪_E`. For a separated finite-type `Ω`-scheme `X`, write `a_X` for its structure
morphism. The comparison identifies

$$
\overline{\mathbf Q}_{\ell}\otimes_{\mathcal O_E}
  \Gamma(\operatorname{Spec}\Omega, H^i(Ra_{X,*} N))
\quad\text{and}\quad
H^i\bigl(X,\overline{\mathbf Q}_{\ell}\otimes^{\mathbf L}_{\mathcal O_E}N\bigr)
$$

for every integral pro-étale module `N` in degree zero and every integer `i`. The right-hand
side is `gradedHom ℓ Ω (-i)` of the rational derived direct image. The isomorphism is natural
in `N` and is compatible with pullback along maps `g` of the separated finite-type schemes,
with any coefficient map `Lg^* N ⟶ N'` in the integral derived category.

## Direct image and pullback

For a map of commutative condensed coefficient rings `a`, the comparison
`derivedUpperStarExtendScalarsPushHom a f` is the mate of the derived pullback comparison.
The theorem `isIso_rationalizationPushHom_app_of_isGE` applies this comparison to a bounded
below complex along a quasi-compact and quasi-separated morphism. The coefficient map
factors through `E`, and each of the comparisons for `𝒪_E ⟶ E` and
`E ⟶ ℚ̄_ℓ` is an isomorphism by `Langlands.Correspondence.Laumon.ExtendScalarsPushComparison`.
Exactness of the first scalar extension preserves the lower bound. The composition formula
`derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso` identifies the composite
with the comparison for `𝒪_E ⟶ ℚ̄_ℓ` after applying the isomorphism for composite scalar
extension. Canceling this isomorphism proves invertibility.

The theorem `extendScalars_map_derivedPushforwardPullbackOver` proves the compatibility
square before applying any cohomology functor. Naturality moves the comparison past the
map `Rg_* c`, and the mate identity `unit_mateEquiv` moves it past the unit of
`Lg^* ⊣ Rg_*`. The direct-image composition identity
`derivedUpperStarExtendScalarsPushHom_comp_app` moves the comparison past the isomorphism
for `Ra_{X,*} Rg_*`. The lemma `derivedUpperStarExtendScalarsPushHom_app_eqToHom` handles
the transport along `g ≫ a_X = a_Y`.

## Sections on the point and the resulting isomorphism

The isomorphism `rationalizationGradedHomIso` first uses `gradedHomIsoPointSections` to
express the graded Hom on the point as sections of cohomology. The point scalar extension
is exact, so its derived functor acts on cohomology by ordinary scalar extension.
`pointModExtendScalarsIso` identifies it with scalar extension through `E`, and
`pointSectionsExtendScalars` interchanges this functor with the sections of a module on
the geometric point. Restriction of scalars along the universe lift gives the
`ℚ̄_ℓ`-module in the stated universe.

`rationalPushforwardIso` first applies the point isomorphism in reverse, then applies
graded Hom to the direct-image comparison on complexes concentrated in degree zero.
`rationalPushforwardComparison` pastes the naturality square of the point isomorphism
with the image under graded Hom of the direct-image compatibility square.

The scalar extension step is part of the λ-adic construction in Deligne's *Rapport sur la
formule des traces*, SGA 4½, §§2.9–2.11. The pro-étale treatment of rational coefficients
by passage through finite extensions is in Bhatt–Scholze, *The pro-étale topology for
schemes*, §6.8, especially Lemma 6.8.2. The Lean proof uses the direct-image comparisons
of `weil-conjectures` and the Library's comparison for sections on a geometric point.
