# Stable fibre matching at the real place of the Harris division datum

The module `Langlands.Shimura.Unitary.HarrisClozelRealPlaceMatching` (namespace
`Langlands.Shimura.HarrisClozel`) proves the real-place case of the stable matching
`IsPlaceStableFibreMatching` (module `HarrisClozelPlaceStableFibreMatching`) of the group `G_ℚ` of
units of the Harris division datum and its unitary group `G₀`. Functions that are products over
the real places of `E` match when their factors are associated in the sense of the Library's
`ClozelRealPlace.IsAssociated` (module `Shimura/Unitary/HarrisClozelRealPlaceInputs`). It is the
real-place analogue of `isPlaceStableFibreMatching_of_placesAbove` in the module
`HarrisClozelRationalPlaceProduct`.

## Setting

`D` is the Harris division datum and `C : HarrisSignatureCharts D.toSecondKindInvolution n Φ` the
Library's archimedean charts, as in the module `HarrisClozelRealPlaceCharts`. For a real place
`τ : E →+* ℝ`, `σ_τ = realFactorInvolution D C τ` is the signature involution of the factor
`Unit → M_n(ℂ)`, `θ_τ = σ_τ.inverseUnits.toMonoidHom` the twist `g ↦ σ_τ(g)⁻¹` of
`GL_n(ℂ) = ClozelRealPlace.ComplexGroup n`, `U_τ = σ_τ.unitary` its unitary group with the
inclusion `σ_τ.unitary.subtype`, and `realFactorPoint D C a τ` the chart image of the point
`1 ⊗ a` for `a : Aˣ`. `GL_n(ℂ)` carries the Borel σ-algebra
(`ClozelRealPlace.complexGroup_borelSpace`), and `U_τ` the induced one.

`a : Aˣ` is unitary (`ha : a ∈ D.involution.unitary`) and regular (`hreg :
JacquetLanglands.IsRegular F A a`). `placeTwistedFibre D a v`, `placeUnitaryStableSet D a v`,
`divisionRationalLocalTwist D v` and `divisionRationalLocalPoint D v a` are the Library's twisted
norm fibre over `1 ⊗ a`, the points of `G₀(ℚ_v)` conjugate to `1 ⊗ a` in `G_ℚ(ℚ_v)`, the twist and
the point at a place `v` of `ℚ`; here `v = .inl Rat.infinitePlace` is the real place.

## Definitions

- `IsRealFactorStableMatching D C ha hreg τ mG mG' φ f`: for measures `mG` on `GL_n(ℂ)` and
  `mG'` on `U_τ` and functions `φ` on `GL_n(ℂ)` and `f` on `U_τ`, the stable fibre matching
  `IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`) of `φ` and `f` for
  `θ_τ`, the point `p = realFactorPoint D C a τ` and the inclusion of `U_τ`, for every point `y₀`
  of the fibre `{y | y θ_τ(y) = p}`, all representatives `rD` of its twisted classes, all
  representatives `rU` of the conjugacy classes of the points of `U_τ` conjugate to `p` in
  `GL_n(ℂ)`, and all `gU` with `rU.rep l = (gU l)⁻¹ p (gU l)`. The side conditions of
  `IsStableFibreMatching` are supplied by the module `HarrisClozelRealPlaceCharts`
  (`realFactorTwist_involutive`, `realFactorTwist_point`, `commute_realFactorPoint`,
  `exists_realFactorUnitary_eq`, `realFactorTwist_unitary`).

## Results

- `isRealFactorStableMatching_of_isAssociated D C ha hreg τ hA`: if
  `hA : ClozelRealPlace.IsAssociated σ_τ mG mG' φ f`, then
  `IsRealFactorStableMatching D C ha hreg τ mG mG' φ f`.
- `isPlaceStableFibreMatching_of_realPlaces D C ha hreg s mG mG' φ f h hy₀ rD rU gU hgU`: let
  `s : Fin m ≃ (E →+* ℝ)` enumerate the real places of `E`, and for each `i` let `mG i` and
  `mG' i` be right-invariant Haar measures on `GL_n(ℂ)` and `U_{s i}`, and `φ i`, `f i` functions
  with `h i : IsRealFactorStableMatching D C ha hreg (s i) (mG i) (mG' i) (φ i) (f i)`. Then,
  for every point `y₀` of `placeTwistedFibre D a v` at the real place `v` and all
  representatives `rD`, `rU`, `gU` as in `IsPlaceStableFibreMatching`, the functions
  `y ↦ Π_i φ i ((realFactorsFinEquiv D C s y) i)` on `G_ℚ(ℚ_∞)` and
  `u ↦ Π_i f i ((realFactorsUnitaryEquiv D C s u) i)` on `G₀(ℚ_∞)` satisfy
  `IsPlaceStableFibreMatching` for the measures `Measure.map (realFactorsFinEquiv D C s).symm
  (Measure.pi mG)` and `Measure.map (realFactorsUnitaryEquiv D C s).symm (Measure.pi mG')`.

## Proof

- `isRealFactorStableMatching_of_isAssociated` applies `isStableFibreMatching_of_isAssociated_real`
  (module `HarrisClozelRealAssociatedStableMatching`) to `σ_τ`. Its signature hypothesis is
  `realFactorInvolution_apply`, and the regularity of the point is `isRegular_realFactorPoint`.
- `isPlaceStableFibreMatching_of_realPlaces` follows the proof of
  `isPlaceStableFibreMatching_of_placesAbove`. The isomorphism `realFactorsFinEquiv` carries the
  twist, the point and the unitary group of `G_ℚ(ℚ_∞)` to the products of those of the factors
  (`realFactorsFinEquiv_twist`, `realFactorsFinEquiv_point`, `realFactorsUnitaryEquiv_apply`).
  It moves the point `y₀` and the representatives to the product
  (`mapFibreRepresentatives`, `mapStableRepresentatives`). Factor representatives are then chosen
  (`nonempty_factorRepresentatives`), the factor matchings `h i` are combined by
  `isStableFibreMatching_pi` (module `HarrisClozelProductStableMatching`), and the result is
  carried back by `IsStableFibreMatching.of_equiv` (module `HarrisClozelStableMatchingTransport`).
  The topological facts needed along the way are: `GL_n(ℂ)` is Hausdorff, second countable and
  locally compact (`complexGroup_secondCountableTopology`, `complexGroup_locallyCompactSpace`);
  the twists of the factors are continuous, because their product is conjugate to the continuous
  twist of `G_ℚ(ℚ_∞)`; and each `U_τ` is closed, hence locally compact.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991). Section 4.3 (printed p. 122 onwards) compares the stable
twisted orbital integrals of the group of units of the division algebra with the stable orbital
integrals of its unitary group, place by place. (4.15)(i), Section 4.4, printed p. 125, defines
the association of local functions by equality of these integrals. At the real place of `ℚ` the
groups are products over the real places of the totally real field, with the signatures of
Hypothèse 5.1 (printed pp. 130-131). The module derives the matching at the real place of `ℚ`
for product functions from the association at each factor. The derivation is internal to the
Library; Clozel does not state it separately.

## Scope

- Only product functions and product measures, carried to `G_ℚ(ℚ_∞)` and `G₀(ℚ_∞)` by the chart
  decompositions; other functions on the real points are not covered.
- Only regular unitary `a`.
- The theorem assumes the factor matchings. It does not provide associated functions: those come
  from the Library's real-place inputs `ClozelRealPlace.HarrisClozelRealPlaceInputs`, through
  `isRealFactorStableMatching_of_isAssociated`.
