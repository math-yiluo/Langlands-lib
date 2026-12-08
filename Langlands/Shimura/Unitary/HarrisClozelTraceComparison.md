# The twisted trace of the Harris division group and the trace of its unitary group

## Overview

The module `Langlands.Shimura.Unitary.HarrisClozelTraceComparison` proves, in
`divisionTwistedTrace_eq_half_unitaryTrace`, the identity

`tr(R(φ) I_θ) = tr(r(f)) / 2`

of Clozel's Lemma 4.6 between the twisted trace of a test `φ` on the canonical quotient of the
Harris division group `Gd` and the trace of a test `f` on the canonical quotient of the unitary
group `G₀ = D.rationalUnitaryGroupScheme`. The identity is proved from the actual trace
expansions of the two operators in the Library. Three hypotheses concern adelic total weights:
the sums `divisionFibreTotalWeight` over quadratic idèle norm classes and
`unitaryContributingTotalWeight` over contributing Gram classes. `hassoc` requires these total
weights to agree for matched rational classes, and `hd0`, `hu0` require them to vanish for rational
classes without a partner. Only the division test is factored over places; the theorem assumes no
factorization of `f` and no association of local tests. These three hypotheses are not proved
here: deriving them from the association of the local tests at the individual places (Clozel's
(4.15)) is a separate step. The other hypotheses concern measures, the archimedean place and
regularity.

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, `A` a
finite-dimensional central `F`-algebra that is a division ring, and
`D : CentralSimpleUnitaryData E F A n` the unitary datum with involution `D.involution` and twisted
norm `N(δ)` (`twistedNorm`). `hG₀` and `hG` state that `G₀` and `Gd` are connected reductive.

On the division side, `Nd` is the norm-one subgroup of the adelic points `AG` of `Gd`, `Γ` its
principal points, `θN` the involution `x ↦ σ(x)⁻¹` on `Nd`, `coord` the identification of the
adelic points of `Gd` with `(𝔸_E ⊗_E A)ˣ` and `s` the extension of the involution to
`𝔸_E ⊗_E A`. The operator `R(φ) I_θ` is `divisionCanonicalTwistedIntegratedAction D hdiv hG φ hφI`
(module `HarrisClozelCompactTraceFormulas`), and `φ¹ = canonicalNormOneTest F Gd hG φ` is the
normalized norm-one average of `φ`.

On the unitary side, `N₀` and `Γ₀` are the norm-one adelic and principal points of `G₀`, the
operator `r(f)` is `canonicalIntegratedAction ℚ G₀ hG₀ f hfI`, and
`f¹ = canonicalNormOneAverage ℚ G₀ hG₀ f`. For `q ∈ Γ₀`, its coordinate is
`rationalNormOneEquiv D q` in the unitary group of `D.involution`, viewed in `Aˣ`.

`divisionFibreTotalWeight`, `unitaryContributingTotalWeight` (module
`HarrisClozelGeometricComparison`) and `divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq` (module
`HarrisClozelDivisionUnitaryCentralizers`) are as in the modules named.

## Results

- `IsUnitaryContributingPoint D hG₀ f q` (definition): `f¹` is nonzero at some conjugate
  `x⁻¹ q x`, `x ∈ N₀`. The predicate holds at every principal point of a contributing rational
  conjugacy class; the geometric side of the trace formula for `f` chooses one representative of
  each such class.
- `isConj_twistedNorm_of_isTwistedConjugate`: if `x, y ∈ Nd` are twisted conjugate under `Γ` and
  `s.twistedNorm (coord x) = s.twistedNorm (1 ⊗ δx)`, `s.twistedNorm (coord y) = s.twistedNorm
  (1 ⊗ δy)` for units `δx`, `δy` of `A`, then `N(δx)` and `N(δy)` are conjugate in `Aˣ`.
- `exists_mem_divisionFibreRepresentatives_isConj`: for units `δ k` and points `r k ∈ Γ` with
  matching coordinate twisted norms, a point `z ∈ Γ` twisted conjugate to some `r i` whose
  coordinate twisted norm is that of `1 ⊗ δ'` has a least fibre index
  `k₀ ∈ divisionFibreRepresentatives D δ r` with `N(δ k₀)` conjugate to `N(δ')`.
- `isConj_coord_of_isTwistedConjugate`: conjugate points of `Γ₀` (twisted conjugacy for the
  identity) have conjugate coordinates in `Aˣ`.
- `divisionTwistedTrace_eq_half_unitaryTrace`: let `p` be a finite place of `F` with an
  identification `tp` of `F_p ⊗_F A` with a central division algebra `Δ` over `F_p`, let `φ` be a
  smooth compactly supported integrable test on `AG`, factored over a finite set `S` of places as
  `fLocal` with levels `U` (`hfac`) and with regular twisted norm support at `p` (`hsupp`), let
  `μreal` be a Haar measure on the complex group, and let `f` be a smooth compactly supported
  integrable test on the adelic points of `G₀`. Let `μF δ` be regular Haar measures on the fibre
  centralizers `C_δ = divisionNormOneFibreCentralizer D δ`, with measures `νF δ` on `C_δ \ Nd`
  and `νΓF δ` on `(Γ ∩ C_δ) \ C_δ` compatible with Haar measure and with `μF δ`. Assume:
  - (`hadm`) every twisted centralizer of a point `z ∈ Γ` carries a right-invariant measure,
    finite on compacts and positive on open sets, with compatible quotient measures for Haar
    measure on `Nd` and for counting measure on its principal points;
  - (`hsign`) for every unit `δ` with regular twisted norm and every point `z ∈ Γ` contributing to
    `φ¹` whose coordinate twisted norm is that of `1 ⊗ δ`, the archimedean chart data
    `HasAlgebraChartTwistedData D S fLocal μreal δ` hold;
  - (`hreg`) the coordinate of every contributing point of `G₀` is regular over `F`;
  - (`hw`) for every unit `δ` with regular twisted norm equal to the coordinate of a contributing
    point of `G₀`, the fixed field `regularNormFixedField` of `δ` has a real place;
  - (`hνC`) for every unit `δ` with regular twisted norm and every `q ∈ Γ₀` with coordinate
    `N(δ)`, some measure on `C(q) \ N₀` is compatible with Haar measure on `N₀` and the image of
    `μF δ` under `divisionUnitaryCentralizerEquiv`;
  - (`hassoc`) for every such `δ` and contributing `q`, `divisionFibreTotalWeight D δ (νF δ) φ¹`
    equals `unitaryContributingTotalWeight` of `δ` at `q` for the image of `μF δ` and `f¹`;
  - (`hd0`) for every unit `δ` with regular twisted norm whose `1 ⊗ δ` has the coordinate twisted
    norm of a point contributing to `φ¹`, if `N(δ)` is conjugate to the coordinate of no
    contributing point of `G₀`, then `divisionFibreTotalWeight D δ (νF δ) φ¹ = 0`;
  - (`hu0`) for every such `δ` and contributing `q` with coordinate `N(δ)`, if no point
    contributing to `φ¹` has a coordinate twisted norm `s.twistedNorm (1 ⊗ δ')` with `N(δ')`
    conjugate to `N(δ)`, then the unitary total weight of `δ` at `q` is `0`.

  Then `operatorTrace (R(φ) I_θ) = operatorTrace (r(f)) / 2`.

## Proofs

`isConj_twistedNorm_of_isTwistedConjugate` writes the principal point conjugating `x` to `y` as
the norm-one point of a rational unit `q` of `A`. The twisted norm of the coordinate of `y` is then
the conjugate of that of `x` by `1 ⊗ q`, so `1 ⊗ N(δy)` is conjugate to `1 ⊗ N(δx)` by `1 ⊗ q`;
the injectivity of `a ↦ 1 ⊗ a` from `Aˣ` to `(𝔸_E ⊗_E A)ˣ` gives the conjugacy in `Aˣ`.

`exists_mem_divisionFibreRepresentatives_isConj` applies the previous lemma to `r i` and `z`, takes
the least element `k₀` of the fibre index set of `δ i` (which contains `i`), and composes the
conjugacy of `N(δ k₀)` with `N(δ i)` with that of `N(δ i)` and `N(δ')`.

`isConj_coord_of_isTwistedConjugate` transports the conjugating principal point by the group
isomorphism `rationalNormOneEquiv D`.

`divisionTwistedTrace_eq_half_unitaryTrace`:

1. The trace expansions `divisionCanonicalTwistedTraceExpansion` and
   `rationalUnitaryCanonicalTraceExpansion` (module `HarrisClozelCompactTraceFormulas`) write the
   two traces as geometric sides over contributing twisted classes `rd₀` of `φ¹` and `ru` of `f¹`.
2. `exists_simpleTraceGeometricExpansion_norm_mem` (module `HarrisClozelUnitaryNormRepresentatives`)
   with the set `unitaryLeastCoordinates D ru` (module `HarrisClozelGeometricMatchedUnits`)
   reselects the representatives `r'` of the division side and units `δ'` such that each `N(δ' k)`
   is in that set or has no `Aˣ`-conjugate in it. The second case covers the division classes
   without a unitary partner.
3. `exists_canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_regularSupport` (module
   `HarrisClozelRegularFibreExpansion`) gives units `δd` with regular twisted norms and writes the
   division trace `t_d` as half a sum over twisted norm fibres, with the measures of `hadm` and the
   chart data of `hsign`.
4. `geometricSide_eq_half_of_totalWeights` (module `HarrisClozelGeometricMatchedUnits`) gives
   `t_d = t_u / 2`. Its dichotomy for `δd` follows from that of `δ'` in step 2, since
   `N(δd k) = N(δ' k)` by injectivity of `a ↦ 1 ⊗ a`. Its vanishing hypotheses are `hd0` and `hu0`
   after the translations of conjugacy: `isConj_coord_of_isTwistedConjugate` relates a contributing
   point of `G₀` to the representative of its class, and
   `exists_mem_divisionFibreRepresentatives_isConj` relates a point contributing to `φ¹` to a least
   fibre index.

## Origin

L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991). §§4.2–4.3, (4.4)–(4.5) and (4.13)–(4.14) (printed pp.
122–125) give the stabilized trace formulas for the unitary group and the twisted trace formula for
`D^×`. §4.4 (printed pp. 125–126) imposes in (4.15) the association of the tests: equality and
vanishing of orbital integrals at each place. Lemma 4.6 (printed p. 126) then gives
`tr(R(φ) I_θ) = (1/2) tr(r(f))` for factored associated tests under real and regular elliptic
hypotheses, by comparing the geometric sides class by class. Here the class-by-class comparison is
assembled from the Library's expansions, with the equality and vanishing of the adelic total
weights taken as the hypotheses `hassoc`, `hd0` and `hu0`. The passage from Clozel's placewise
association (4.15) to these adelic hypotheses is a separate step that this module does not take.
The translation lemmas and the hypothesis bookkeeping are derived for the Library's indexing of the
two geometric sides.
