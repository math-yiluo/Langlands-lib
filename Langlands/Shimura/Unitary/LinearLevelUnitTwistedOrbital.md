# The unit twisted orbital integral on `∏_{w ∣ p} GL_n(K_w)` at an unramified prime

The module `Langlands.Shimura.Unitary.LinearLevelUnitTwistedOrbital` computes the twisted
orbital integral of the indicator of the hyperspecial subgroup
`linearLevel = ∏_{w ∣ p} GL_n(O_w)` of `∏_{w ∣ p} GL_n(K_w)`, twisted by `θ(x) = ρ(x)⁻¹`, at an
element `δ` whose twisted norm is integral regular, at a rational prime `p` unramified in `K`.
The value is the quotient `μ_G(linearLevel) / μ_C(C ∩ linearLevel)` of the Haar measures of the
hyperspecial subgroup in `∏_{w ∣ p} GL_n(K_w)` and in the twisted centralizer `C` of `δ`. This
is the unit term of twisted orbital integrals at the good places in the comparison of the
twisted trace formula for `GL_n` over `K` with the trace formula of the unitary group. The
module also supplies the topology needed for this: continuity of the conjugations of an
unramified chart, local compactness and second countability of `∏_{w ∣ p} GL_n(K_w)`, and
compactness and openness of `linearLevel`.

## Setting

`E` is a totally real number field, `K` a totally complex quadratic extension of `E`, and
`D : CentralSimpleUnitaryData E K A n` a central simple unitary datum. For a prime `p` and the
place `rationalPrimePlace p` of `ℚ` at `p`, `MatrixProduct K (rationalPrimePlace p) n` is the
product `∏_{w ∣ p} M_n(K_w)` over the places `w` of `K` above `p`
([`KottwitzChart`](KottwitzChart.md)), with the product topology; `LinearPoints K n p` is its
group of units `∏_{w ∣ p} GL_n(K_w)`, with the topology of units and the Borel structure
`linearMeasurableSpace` of [`UnitarySphericalFundamentalLemma`](UnitarySphericalFundamentalLemma.md).
`integralMatrices K (rationalPrimePlace p) n` is the subring of matrices with entries in `O_w` at
every `w` ([`KottwitzChart`](KottwitzChart.md)), and `linearLevel K n p` is its group of units.

`c` is an unramified chart for `D.toSecondKindInvolution` at `p`
([`KottwitzChart`](KottwitzChart.md)): matrix charts `K_w ⊗_K A ≃ M_n(K_w)`, ring maps
`c.conj w : K_{w̄} → K_w` mapping `O_{w̄}` into `O_w` (`c.conj_integer`), and the identity
`ρ(x)_w(k, l) = c.conj w (x_{w̄}(rev l, rev k))`, `rev` the order-reversing permutation of `Fin n`, for the involution `ρ` transported to
the charts (`c.involution_eq`, with `ρ = transportedInvolution`). `chartTwist c` is the twist
`θ` of `∏_{w ∣ p} GL_n(K_w)` of
[`UnitarySphericalFundamentalLemma`](UnitarySphericalFundamentalLemma.md); by
`chartTwist_eq_inverseUnits` of [`PadicTwistedChartCoset`](PadicTwistedChartCoset.md),
`θ(x) = ρ(x)⁻¹` for `ρ = padicMatrixInvolution` in the charts of `c`. `IsIntegralTwistedRegular c δ`
([`PadicTwistedChartCoset`](PadicTwistedChartCoset.md)) says that `δ ∈ linearLevel` and that
the twisted norm `twistedNorm c δ = δ θ(δ)` is integral regular: at every place `w ∣ p` its
component and that of its inverse have entries in `O_w`, and its characteristic polynomial
over `O_w` is separable.

For a group `G`, an endomorphism `θ` and `δ ∈ G`, `C = twistedCentralizer θ δ` is the subgroup
of `x` with `x⁻¹ δ θ(x) = δ`, and `twistedOrbitalIntegral θ δ ν f = ∫_{C \ G} f(x⁻¹ δ θ(x)) dν(x)`
for a measure `ν` on the coset space `LeftQuotient C`
([`TwistedOrbital`](../../TraceFormula/TwistedOrbital.md)). `IsCompatible C μG μC ν` says that
`ν` is a quotient of the measure `μG` on `G` by the measure `μC` on `C`: `ν` is nonzero, regular
and invariant under right translations, and for every compactly supported continuous `f` on `G`
the `μC`-average of `f` over the cosets is `ν`-integrable with `ν`-integral equal to
`∫ f dμG` (the Weil integral formula)
([`QuotientMeasure`](../../Analysis/Local/QuotientMeasure.md)).

The first group of results is in the namespace `Langlands.Shimura.KottwitzUnramified`; the rest
is in `Langlands.Shimura.UnitaryFundamentalLemma`.

## Results

### Continuity of the chart conjugations

- `continuous_of_map_adicCompletionIntegers f hf hm hm0`: for a number field `F`, finite places
  `w, w'` of `F`, and a ring map `f : F_{w'} → F_w` mapping `O_{w'}` into `O_w` (`hf`), if some
  natural number `m ≠ 0` (`hm0`) lies in the prime `w` (`hm`), then `f` is continuous. Proof:
  `f` is additive, so continuity at `0` suffices. A neighbourhood of `0` in `F_w` contains a
  ball `{y | v_w(y) < γ}`. As `v_w(m) < 1` and the value group `ℤᵐ⁰` is archimedean, some
  power satisfies `v_w(m)^k < γ`. The set `m^k O_{w'}` is a neighbourhood of `0` in `F_{w'}`, and
  for `x = m^k y` with `y ∈ O_{w'}`, `f(x) = m^k f(y)` has `v_w(f(x)) ≤ v_w(m)^k < γ`.
- `natCast_mem_of_finitePlacesAbove p w`: the rational prime `p` lies in every prime `w` of
  `𝓞 K` above `p` (from `natCast_mem_rationalPrimePlace` of
  [`HarrisCMTypePlaces`](HarrisCMTypePlaces.md) and `Ideal.mem_of_liesOver`).
- `UnramifiedChart.continuous_conj c w`: every conjugation `c.conj w : K_{w̄} → K_w` of an
  unramified chart at `p` is continuous (the first item with `m = p`).
- `UnramifiedChart.continuous_transportedInvolution c`: the transported involution
  `ρ = transportedInvolution` is continuous on `∏_{w ∣ p} M_n(K_w)`, since each entry of `ρ(x)`
  is `c.conj w` applied to an entry of `x` (`c.involution_eq`).

### Topology of `∏_{w ∣ p} GL_n(K_w)` and of `linearLevel`

- `matrixProduct_locallyCompactSpace K n p` and `matrixProduct_secondCountableTopology K n p`:
  `∏_{w ∣ p} M_n(K_w)` is locally compact and second countable, being a finite product of
  finite products of the completions `K_w`, which are locally compact
  (`finiteCompletion_locallyCompactSpace` of
  [`AdelicSpaceLevelTopologyProof`](../../Global/AdelicSpaceLevelTopologyProof.md)) and second
  countable (`finiteCompletion_secondCountableTopology` of
  [`AdelesSecondCountable`](../../Global/AdelesSecondCountable.md)).
- Scoped instances `linearLocallyCompactSpace` and `linearSecondCountableTopology`:
  `LinearPoints K n p = ∏_{w ∣ p} GL_n(K_w)` is locally compact and second countable. The
  topology of units is induced by the closed embedding `x ↦ (x, x⁻¹)` into
  `M × Mᵐᵒᵖ`, `M = ∏_{w ∣ p} M_n(K_w)`.
- `isOpen_integralMatrices K n p` and `isCompact_integralMatrices K n p`: the integral
  matrices form the product of the sets `O_w` over all places and entries, which is open (a
  finite product of open sets) and compact (`isCompact_adicCompletionIntegers` of
  [`IntegralFiniteAdeles`](../../Global/IntegralFiniteAdeles.md)).
- `linearLevel_isOpen K n p` and `linearLevel_isCompact K n p`: `linearLevel` is open and
  compact in `∏_{w ∣ p} GL_n(K_w)`, as the units of an open, respectively compact, submonoid
  (Mathlib's `Submonoid.isOpen_units` and `Submonoid.units_isCompact`).

### The twist and the unit orbital integral

- `continuous_chartTwist c`: `θ = chartTwist c` is continuous. Proof: `θ(x) = ρ(x)⁻¹`, whose
  matrix is `ρ(x⁻¹)` and whose inverse has matrix `ρ(x)`. Both are continuous in `x` by the
  continuity of `ρ` (`padicMatrixInvolution_eq_transportedInvolution` of
  [`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md) and
  `UnramifiedChart.continuous_transportedInvolution`).
- `chartTwist_mem_linearLevel c hx`: `θ` maps `linearLevel` into itself, since `ρ` preserves
  the integral matrices (`padicMatrixInvolution_mem_integralMatrixOrder` of
  [`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md)).
- `linearLevelUnitMass c μG μC`, for `δ ∈ ∏_{w ∣ p} GL_n(K_w)`, a measure `μG` on
  `∏_{w ∣ p} GL_n(K_w)` and a measure `μC` on the twisted centralizer `C` of `δ` for
  `θ = chartTwist c`: the quotient `μG(linearLevel) / μC(C ∩ linearLevel)` in `[0, ∞]`, where
  `C ∩ linearLevel` is the preimage of `linearLevel` under the inclusion of `C`.
- `linearLevelUnitMass_pos_lt_top c μG μC`: for Haar measures `μG` and `μC` (with `μC` regular
  and right invariant), `0 < linearLevelUnitMass c μG μC < ∞`. Proof: `unitMass_pos_lt_top` of
  [`UnitTwistedOrbitalCoset`](../../TraceFormula/UnitTwistedOrbitalCoset.md); `linearLevel` is
  compact and open, and its preimage in the closed subgroup `C` is compact and open and
  contains `1`.
- `twistedOrbitalIntegral_linearLevel_of_isIntegralTwistedRegular c hunr hδ μG μC ν hν` (main
  theorem): let `K` be unramified at `p` (`hunr`) and `δ` satisfy `IsIntegralTwistedRegular c δ`
  (`hδ`). Let `μG` be a Haar measure on `∏_{w ∣ p} GL_n(K_w)`, `μC` a regular, right-invariant
  Haar measure on the twisted centralizer `C` of `δ` for `θ = chartTwist c` (with given Borel
  structures on `C` and on `LeftQuotient C`), and `ν` a measure on `LeftQuotient C` with
  `IsCompatible C μG μC ν` (`hν`). Then

  `twistedOrbitalIntegral θ δ ν (indicator of linearLevel) = (linearLevelUnitMass c μG μC).toReal`,

  that is, `μG(linearLevel) / μC(C ∩ linearLevel)`, a finite positive real number by the item
  `linearLevelUnitMass_pos_lt_top`.

  Proof: `twistedOrbitalIntegral_unit_of_coset` of
  [`UnitTwistedOrbitalCoset`](../../TraceFormula/UnitTwistedOrbitalCoset.md), for the
  continuous twist `θ` and the compact open subgroup `linearLevel`, which `θ` preserves. Its
  remaining hypotheses are `δ ∈ linearLevel` (part of `hδ`) and the twisted coset condition:
  every `x` with `x⁻¹ δ θ(x) ∈ linearLevel` lies in `C · linearLevel`, which is
  `isTwistedCosetCondition_chartTwist_linearLevel` of
  [`PadicTwistedChartCoset`](PadicTwistedChartCoset.md). Under the coset condition the orbit
  function of the indicator on `C \ ∏_{w ∣ p} GL_n(K_w)` is the indicator of the image of the
  single double coset `C · linearLevel`, whose `ν`-measure is the stated quotient.

## Scope

Regularity of `μG` is not assumed separately: it follows from the Haar property on the locally
compact, second countable group `∏_{w ∣ p} GL_n(K_w)`. The Borel structures on `C` and
`LeftQuotient C`, and regularity and right invariance of `μC`, are hypotheses. Regularity is
assumed for the twisted norm `δ θ(δ)` over the integers, not for `δ`. Ramified primes and
elements whose twisted norm does not have regular reduction are not covered. The module does
not compare the value with an orbital integral on the unitary group; the corresponding unit
orbital integral on the unitary group is computed in
[`UnitaryLevelUnitOrbital`](UnitaryLevelUnitOrbital.md).

## Origin

That the twisted orbital integral of the unit of the Hecke algebra at an integral element
whose twisted norm has regular reduction is the volume quotient `vol(K) / vol(C ∩ K)` is used
in comparisons of twisted and ordinary trace formulas at good places (as in Clozel's base
change comparison for unitary groups). Its input is the twisted coset condition of
[`PadicTwistedChartCoset`](PadicTwistedChartCoset.md), which rests on integral units of
unramified extensions of local fields being norms of integral units (Serre, *Local Fields*,
Chapter V, §2, Proposition 3 and its Corollary, printed p. 82, `serre-1979-local-fields`). The
continuity of the chart conjugations, the topology of `∏_{w ∣ p} GL_n(K_w)` and the
specialization to `linearLevel` are derived here for the Library.
