# Adelic measures and integrability in the sign data of a regular twisted norm fibre

`DivisionFibreSignData D δ w v e τ hdiv hG μreal f μC x hx` in `HarrisClozelCanonicalFibreSign` collects the hypotheses under which the real sign translation preserves the fibre orbital integral of a canonical norm-one test at a point `x` of the twisted norm fibre of `δ`. It has three parts. The first two concern the component of `x` at a complex place `v` of `F`, read in `GL_n(ℂ)` through a chart `e` and twisted by a real involution `τ` of `M_n(ℂ)`: regularity of its twisted norm, and measure and trace-density data on its twisted centralizer. The third part is adelic. The adelic data are a right-invariant Haar measure `μF` on the full adelic twisted centralizer of `x`, matched with `μC`; a compatible quotient measure `νF`; and integrability of two orbit functions. This module constructs the measures of the adelic part and derives the integrability from closedness of twisted orbits. The sign data at `x` then reduce to the two parts at `v` and the closedness of the adelic twisted orbits of `x` and of its sign translate. The argument is derived. It serves the factor `1/2` of Clozel (1991, §4.3, pp. 122–125, Lemma 4.6), which needs sign invariance of these orbital integrals. The division section takes `D : CentralSimpleUnitaryData E F A n`, whose definition requires `1 < n`.

Notation: `Gd` is the Harris division group, `AG` its adelic points, `Nd` the norm-one subgroup, `θ` Clozel's involution `divisionAdelicInvolution D` on `AG` as a monoid homomorphism, `θc` the same involution as a continuous group automorphism, and `θN` its restriction `divisionNormOneInvolution D` to `Nd`. Quotients `LeftQuotient H` carry the Borel σ-algebra of the quotient topology.

## General lemmas

- `isMulRightInvariant_map_mulEquiv`. The image of a right-invariant measure under a measurable group isomorphism is right-invariant.
- `transportOrbitQuotientMeasure_isFiniteMeasureOnCompacts`. Carrying a quotient measure along an equality of subgroups (`transportOrbitQuotientMeasure`) keeps it finite on compact sets.

## The norm-one centralizer as a topological group

For `m : Nd`, `divisionNormOneCentralizerEquiv D hdiv hG m` is the group isomorphism from `twistedCentralizer θN m` onto `twistedCentralizer θ m.val` that does not change the underlying adelic point. Both groups carry the subspace topology of `AG`.

- `continuous_divisionNormOneCentralizerEquiv` and `continuous_divisionNormOneCentralizerEquiv_symm`. The isomorphism and its inverse are continuous.
- `divisionNormOneCentralizerHomeomorph D hdiv hG m : twistedCentralizer θN m ≃ₜ* twistedCentralizer θ m.val` is the isomorphism as an isomorphism of topological groups. `divisionNormOneCentralizerHomeomorph_apply` states that it agrees pointwise with `divisionNormOneCentralizerEquiv`.
- `isClosed_divisionTwistedCentralizer`. The twisted centralizer of a point `g` of `AG` under `θ` is closed: it is the set where the continuous map `y ↦ y⁻¹ * g * θ y` takes the value `g`.

## Statements

Fix a unit `δ` with regular twisted norm, and let `μC` be a regular right-invariant Haar measure on the fibre centralizer `divisionNormOneFibreCentralizer D δ`.

- `exists_divisionFibreAdelicMeasures`. Let `x : Nd` lie in the twisted norm fibre of `δ` (hypothesis `hx`). Then there are a regular right-invariant Haar measure `μF` on `twistedCentralizer θ x.val` and a measure `νF` on its quotient such that `νF` is compatible with Haar measure on `AG` and `μF` (`IsCompatible`). Moreover `divisionNormOneCentralizerEquiv D hdiv hG x` carries the measure obtained from `μC` along `divisionNormOne_twistedCentralizer_eq_fibreCentralizer` to `μF` (`MeasurePreserving`). The proof carries `μC` to `twistedCentralizer θN x` with `transportOrbitSubgroupMeasure`, which keeps it Haar, regular and right-invariant. It then takes the image `μF` under `divisionNormOneCentralizerHomeomorph`, which is Haar and regular because the map is an isomorphism of topological groups, and right-invariant by `isMulRightInvariant_map_mulEquiv`. Haar measure on `AG` is right-invariant because `Gd` is connected reductive (`adelicHaarUnimodularity`). The twisted centralizer is closed, so `compatibleMeasureExists` gives `νF`.
- `integrable_divisionTwistedOrbitFunction_of_isClosed`. Let `g : AG` have a closed twisted orbit `TwistedOrbit θc g`, and let `νQ` be a measure on the quotient by `twistedCentralizer θ g` that is finite on compact sets. Then `twistedOrbitFunction θ g f` is `νQ`-integrable for every `f : C_c(AG, ℂ)`. This is `twistedOrbitFunction_integrable_of_isClosed` in `Langlands.TraceFormula.TwistedOrbitHomeomorph`.
- `divisionFibreSignData_of_isClosed`. Take also an infinite place `w` of the fixed field of `δ`, a complex place `v` of `F`, a chart `e` of the component of `Gd` at `v` onto `GL_n(ℂ)`, a real involution `τ` of `M_n(ℂ)`, a measure `μreal` on `GL_n(ℂ)` and a test `f : C_c(AG, ℂ)`. Write `loc` for the component at `v` followed by `e`. Let `x : Nd` lie in the twisted norm fibre of `δ`, and assume:
  - `hr`: `ClozelRealPlace.IsRegular (τ.twistedNorm (loc x.val))`;
  - `hreal`: a right-invariant Haar measure `μC₁` on the twisted centralizer of `loc x.val` under `matrixTwistHom τ`, a quotient measure `ν₁` compatible with `μreal` and `μC₁`, and a constant `c` with `HasTraceDensity μC₁ … (twistedCentralizerLie τ (loc x.val)) c`;
  - `hox` and `hoy`: the twisted orbits under `θc` of `x.val` and of `(divisionRegularNormSignUnit D δ w * x).val` are closed in `AG`.

  Then `DivisionFibreSignData D δ w v e τ hdiv hG μreal f μC x hx` holds. The first two parts are `hr` and `hreal`. The measures `μF` and `νF` come from `exists_divisionFibreAdelicMeasures`. Compatible quotient measures are regular (`IsCompatible.regular`), hence finite on compact sets. This persists under transport along `divisionRegularNormSignUnit_mul_fullTwistedCentralizer`. The two integrability conditions then follow from `integrable_divisionTwistedOrbitFunction_of_isClosed` with `hox` and `hoy`.

## Reference

L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145.
