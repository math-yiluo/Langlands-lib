# Stable fibre matching of the unit functions at the good places

Module `Langlands.Shimura.Unitary.HarrisClozelGoodPlaceStableMatching`, namespace
`Langlands.Shimura.HarrisClozel`.

At a good finite place `q` of `ℚ` for the Harris division datum `D`, the characteristic functions
of the good levels of `G_ℚ(ℚ_q)` and `G₀(ℚ_q)` satisfy `IsPlaceStableFibreMatching` at the
fibre of every regular unitary unit `a`, for Haar measures giving the good levels volume one. The
proof transports the regular unit fundamental lemma for unramified unitary data
(`BaseChange.Unitary.unramifiedUnitaryRegularUnitFundamentalLemma`) along the chart of the place.

## Setting

`GQ = divisionRationalGroup D` and `G₀ = D.rationalUnitaryGroupScheme`. For a place `v`, `θ_v =
divisionRationalLocalTwist D v` is the local twist of `G_ℚ(ℚ_v)`, and `j_v` is the inclusion
`G₀(ℚ_v) → G_ℚ(ℚ_v)` induced by `unitaryDivisionInclusion D`. `α = divisionRationalLocalPoint D v a`
is the point with coordinates `1 ⊗ a`. The fibre `placeTwistedFibre D a v` is `{y | y θ_v(y) = α}`.
`placeUnitaryStableSet D a v` is the set of `u ∈ G₀(ℚ_v)` with `j_v(u)` conjugate to `α` in
`G_ℚ(ℚ_v)`. Both are defined in `HarrisClozelPlaceStableFibreMatching`.

For a rational prime `p` and an unramified chart `c` of `D` at `p` (with `p` unramified in `F`,
hypothesis `hunr`), `chartUnitaryDatum c hunr` is the unramified unitary datum of the chart (module
`UnitaryChartDatum`). Its linear group `T.H` is `∏_{w ∣ p} GL_n(F_w)`. Its unitary group is `T.G`,
its twist is `T.twist`, and its hyperspecial levels are `T.KH` and `T.KG`.

## Definitions

* `divisionRationalChartContinuousEquiv D c : G_ℚ(ℚ_p) ≃ₜ* LinearPoints F n p`: the matrix
  coordinates in the charts of `c`, as an isomorphism of topological groups. It is the
  composite of `FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis` with the chart
  isomorphism `chartEquiv c.charts` on unit groups.
* `divisionChartDatumEquiv D c hunr : G_ℚ(ℚ_p) ≃ₜ* (chartUnitaryDatum c hunr).H`: the same map,
  followed by the identification `chartDatumLinearEquiv` of `LinearPoints F n p` with the
  linear group of the chart datum.

## Results

Chart lemmas:

* `divisionRationalChartContinuousEquiv_apply`: the map agrees with `divisionRationalChartUnits`.
* `divisionRationalChartContinuousEquiv_twist`: it carries `θ_p` to `chartTwist c`.
* `divisionRationalChartContinuousEquiv_inclusion`: on `j_p(u)` for `u ∈ G₀(ℚ_p)` it gives the
  unitary chart unit `chartUnit c u`.
* `divisionChartDatumEquiv_apply` and `divisionChartDatumEquiv_twist`: the same for
  `divisionChartDatumEquiv`; the twist becomes `T.twist`.
* `chartDatumUnitaryEquiv_coe_eq`: `chartDatumUnitaryEquiv c hunr u`, viewed in `T.H`, equals
  `divisionChartDatumEquiv D c hunr (j_p u)`.
* `mem_divisionRationalChartLevel_iff_datum`: `y ∈ divisionRationalChartLevel D c` if and only
  if `divisionChartDatumEquiv D c hunr y ∈ T.KH`.
* `isRegularSemisimple_divisionChartDatumEquiv_localPoint`: if `a` is regular
  (`JacquetLanglands.IsRegular F A a`), the image of `1 ⊗ a` is regular semisimple in the chart
  datum.

Transport theorem `sum_twistedOrbitalIntegral_eq_of_unitaryDatum`. Its data:

* an unramified unitary datum `T`;
* topological groups `G` and `U` with `θ : G →* G` and `j : U →* G`;
* `eH : G ≃ₜ* T.H` with `eH (θ y) = T.twist (eH y)`;
* `eG : U ≃ₜ* T.G` with `eG u = eH (j u)` in `T.H`;
* `α ∈ G` and `γ ∈ T.G` with `γ = eH α` and `γ` regular semisimple;
* subgroups `KD ⊆ G` and `KU ⊆ U` with `x ∈ KD ↔ eH x ∈ T.KH` and `u ∈ KU ↔ eG u ∈ T.KG`;
* a point `y₀` with `y₀ θ(y₀) = α`;
* representatives `rD` of the twisted classes of `{y | y θ(y) = α}`;
* representatives `rU` of the classes of `{u | j u is conjugate to α in G}`, with conjugators `gU l`
  such that `j (rU l) = (gU l)⁻¹ α (gU l)`;
* right invariant Haar measures `mG` on `G` and `mG'` on `U` with `mG(KD) = mG'(KU) = 1`;
* a right invariant Haar measure `mC` on the twisted centralizer of `y₀`;
* isomorphisms `cD i` from that centralizer onto the twisted centralizer of `rD i` that fix every
  point of `G`;
* isomorphisms `cU l` onto the centralizer of `rU l` with `j (cU l z) = (gU l)⁻¹ z (gU l)`;
* quotient measures `ν i` and `ν' l` compatible with `mG`, `mG'` and the pushforwards of `mC` by
  `cD i` and `cU l`.

Then

`∑_i TO_θ(rD i, ν i, 1_KD) = ∑_l O(rU l, ν' l, 1_KU)`.

Matching on a chart, `isPlaceStableFibreMatching_indicator_chartLevels`. Let `a ∈ Aˣ` be unitary
and regular, and let `c`, `hunr` be as above. Let `mG` and `mG'` be right invariant Haar measures
on `G_ℚ(ℚ_p)` and `G₀(ℚ_p)`. Suppose they give `divisionRationalChartLevel D c` and
`unitaryLevel c` volume one. Then, for every fibre point `y₀`, every choice of representatives
`rD` and `rU`, and every choice of conjugators `gU`,

`IsPlaceStableFibreMatching D ha hreg (.inr p) hy₀ rD rU gU hgU mG mG' 1_{divisionRationalChartLevel D c} 1_{unitaryLevel c}`.

Matching at the good places, `isPlaceStableFibreMatching_indicator_goodLevels`. The same holds at
every `q` with `IsDivisionGoodPlace D q`, for `divisionGoodLevels D (.inr q)` and
`unitaryGoodLevels D (.inr q)` and Haar measures giving them volume one.

## Proofs

Transport theorem. The Library fundamental lemma is applied to `T` at `γ`. The fibre
representatives give representatives of the twisted classes of `{δ ∈ T.H | T.norm δ is conjugate to
γ}`: if `T.norm δ = h γ h⁻¹`, then the twisted conjugate of `δ` by `h` has norm `γ`, and its
preimage lies in the fibre. Representatives of the classes of `{x ∈ T.G | x is conjugate to γ in
T.H}` come from `rU` by `eG`. The measures on `T.H` and `T.G` are the pushforwards of `mG` and
`mG'`; the levels have volume one there. The reference measure on the centralizer of `γ` is the
pushforward of `mC` along the restriction of `eH` to the twisted centralizer of `y₀`, followed by
the inverse of `T.twistedCentralizerConj` at `h = 1`; this uses `T.norm (eH y₀) = γ`. Orbital
measures with the centralizer measures required by the fundamental lemma exist on the locally
compact second countable groups `T.H` and `T.G` (`compatibleMeasureExists`).

Each quotient measure chosen this way equals the pushforward of `ν i`, respectively `ν' l`, along
the orbit map of `eH`, respectively `eG`, by uniqueness of compatible quotient measures for closed
subgroups (`IsCompatible.unique`). The two centralizer measures agree because conjugation by the
chosen elements fixes every point of the regular centralizer. On the twisted side the conjugator `h`
satisfies `h γ h⁻¹ = γ`. On the ordinary side `eH (gU l) · h` commutes with `γ`. Every element of
the twisted centralizer of `eH y₀` commutes with `T.norm (eH y₀) = γ`, and two elements commuting
with a regular semisimple element commute (`commute_of_commute_regular`). The orbital integrals are
then transported by `integrable_and_twistedOrbitalIntegral_map_equiv`, and the indicator of `T.KH`
composed with `eH` is the indicator of `KD`.

Chart and good places. For the chart theorem, `eH = divisionChartDatumEquiv D c hunr` and
`eG = chartDatumUnitaryEquiv c hunr`. The point `γ` is the image of `1 ⊗ a`, which is fixed by
`T.twist` because `θ_p` fixes `1 ⊗ a` (`divisionRationalLocalTwist_localPoint`). It is regular
semisimple by `charpoly_chartEquiv_divisionRationalLocalPoint`. The level conditions are
`mem_divisionRationalChartLevel_iff_datum` and `chartDatumUnitaryEquiv_mem_KG`. The isomorphisms
`cD j` are the identity between the equal twisted centralizers of
`twistedCentralizer_divisionRationalLocalTwist_eq`. With them, the transported measures of
`IsPlaceStableFibreMatching` are pushforwards (`transportOrbitSubgroupMeasure_eq_map`). The
isomorphisms `cU l` are `placeFibreCentralizerEquiv`. At a good place, `q` is a rational prime
place (`exists_eq_rationalPrimePlace`). The good levels are the chart levels of
`divisionGoodChart D hq` by `divisionGoodLevels_of_isDivisionGoodPlace` and
`unitaryGoodLevels_of_isDivisionGoodPlace`.

## Scope

* Only the good places are treated. Places in a finite exceptional set and the archimedean places
  are not.
* The Haar measures are normalized by giving the good levels volume one; other normalizations are
  not treated.
* `IsPlaceStableFibreMatching` is the equality of stable sums at the norm `1 ⊗ a`. The relation to
  Clozel's stable classes is discussed in `HarrisClozelPlaceStableFibreMatching.md`. The vanishing
  condition at twisted classes whose norm is not unitary (Clozel's (4.15)(ii)) is not treated.

## Origin

Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986), §1,
Theorem and Corollary, pp. 243–244, proves that the unit elements of the spherical Hecke algebras of
an unramified group and of its base change are associated. The Library theorem
`BaseChange.Unitary.unramifiedUnitaryRegularUnitFundamentalLemma` is its regular semisimple
specialization for unramified unitary data. Clozel (1991, §4.4, printed p. 126) takes the
functions `φ_v` and `f_v` at the unramified places `v ∉ S` to be a Hecke function and its base
change image, and notes that they are associated in the sense of (4.15) (printed p. 125). This
module derives the case of the unit functions at the good places of the Harris division datum: it
carries the Library fundamental lemma along the charts of `UnitaryChartDatum`, in the form of the
stable fibre equality (4.15)(i) at regular unitary norms `1 ⊗ a` that `IsPlaceStableFibreMatching`
records.
