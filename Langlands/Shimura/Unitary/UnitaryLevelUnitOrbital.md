# The unit orbital integral on the local unitary group at an unramified prime

The module `Langlands.Shimura.Unitary.UnitaryLevelUnitOrbital` computes the orbital integral of
the indicator of the hyperspecial subgroup `unitaryLevel c` of `G₀(ℚ_p)` at an element `y` whose
matrix coordinates are integral regular, at a rational prime `p` unramified in `K`. The value is
the quotient `μ_G(unitaryLevel c) / μ_C(C ∩ unitaryLevel c)` of the Haar measures of the
hyperspecial subgroup in `G₀(ℚ_p)` and in the centralizer `C` of `y`. This is the unit term
of orbital integrals at the good places in comparisons of trace formulas.

## Setting

`E` is a totally real number field, `K` a totally complex quadratic extension of `E`, and
`D : CentralSimpleUnitaryData E K A n` a central simple unitary datum. For a prime `p` and the
place `rationalPrimePlace p` of `ℚ` at `p`, `G₀(ℚ_p)` is
`PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))`, the
`ℚ_p`-points of the unitary group of `D`. It carries the topology, Borel structure, local
compactness and second countability of points of a finite-type affine group scheme over a
completion ([`AdelicLocalCharacterNorm`](../../Global/AdelicLocalCharacterNorm.md) and
[`LocalModularCharacterAdjointDeterminantStatement`](../../Global/LocalModularCharacterAdjointDeterminantStatement.md);
finite type of the unitary group scheme is
`rationalUnitaryGroupScheme_locallyOfFiniteType` in
[`HarrisNormOneCompactQuotient`](HarrisNormOneCompactQuotient.md)).

`c` is an unramified chart for `D.toSecondKindInvolution` at `p`
([`KottwitzChart`](KottwitzChart.md)), `pointUnit c.charts` gives the matrix coordinates in
`∏_{w | p} M_n(K_w)`, and `unitaryLevel c` is the subgroup of `y ∈ G₀(ℚ_p)` whose matrix
coordinates and those of `y⁻¹` are integral
([`UnitaryUnramifiedBaseChange`](UnitaryUnramifiedBaseChange.md)); it is open and compact
(`unitaryLevel_isOpen`, `unitaryLevel_isCompact` in
[`UnitaryChartIwasawa`](UnitaryChartIwasawa.md)). `IsIntegralRegular g` says that at every place
`w | p` the matrices `g_w` and `g_w⁻¹` have entries in `O_w` and the characteristic polynomial of
`g_w` over `O_w` is separable ([`PadicUnitaryIntegralCoset`](PadicUnitaryIntegralCoset.md)).

For a group `G` and `y ∈ G`, `C = twistedCentralizer (MonoidHom.id G) y` is the centralizer of
`y`, and `orbitalIntegral y ν f = ∫_{C \ G} f(x⁻¹ y x) dν(x)` for a measure `ν` on the coset
space `LeftQuotient C` ([`TwistedOrbital`](../../TraceFormula/TwistedOrbital.md)).
`IsCompatible C μG μC ν` says that `ν` is a quotient of the measure `μG` on `G` by the measure
`μC` on `C`: `ν` is nonzero, regular and invariant under right translations, and for every
compactly supported continuous `f` on `G` the `μC`-average of `f` over the cosets is
`ν`-integrable with `ν`-integral equal to `∫ f dμG` (the Weil integral formula)
([`QuotientMeasure`](../../Analysis/Local/QuotientMeasure.md)).

All declarations are in the namespace `Langlands.Shimura.KottwitzUnramified.PadicCharts`.

## Results

- `mem_unitaryLevel_of_isIntegralRegular D c hy`: if the matrix coordinates
  `pointUnit c.charts (D.unitaryLocalInclusion _ y)` of `y ∈ G₀(ℚ_p)` are integral regular, then
  `y ∈ unitaryLevel c`. Proof: integral regularity includes integrality of the coordinates of
  `y` and `y⁻¹` at every place, which is membership in the integral units of the chart, and
  this corresponds to `unitaryLevel c` by `mem_unitaryLevel_iff`
  ([`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md)).
- `unitaryLevelUnitMass D c μG μC`, for `y ∈ G₀(ℚ_p)`, a measure `μG` on `G₀(ℚ_p)` and a
  measure `μC` on the centralizer `C` of `y`: the quotient
  `μG(unitaryLevel c) / μC(C ∩ unitaryLevel c)` in `[0, ∞]`, where `C ∩ unitaryLevel c` is the
  preimage of `unitaryLevel c` under the inclusion `C → G₀(ℚ_p)`.
- `unitaryLevelUnitMass_pos_lt_top D c μG μC`: for Haar measures `μG` and `μC` (with `μC`
  regular and right invariant), `0 < unitaryLevelUnitMass D c μG μC < ∞`. Proof:
  `unitMass_pos_lt_top` of
  [`UnitTwistedOrbitalCoset`](../../TraceFormula/UnitTwistedOrbitalCoset.md); `unitaryLevel c`
  is compact and open in `G₀(ℚ_p)`, and its preimage in the closed subgroup `C` is compact and
  open and contains `1`.
- `orbitalIntegral_unitaryLevel_of_isIntegralRegular D c hunr hy μG μC ν hν` (main theorem):
  let `K` be unramified at `p` (`hunr`) and `y ∈ G₀(ℚ_p)` with integral regular matrix
  coordinates (`hy`). Let `μG` be a Haar measure on `G₀(ℚ_p)`, `μC` a regular, right-invariant
  Haar measure on the centralizer `C` of `y` (with given Borel structures on `C` and on
  `LeftQuotient C`), and `ν` a measure on `LeftQuotient C` with `IsCompatible C μG μC ν`
  (`hν`). Then

  `orbitalIntegral y ν (indicator of unitaryLevel c) = (unitaryLevelUnitMass D c μG μC).toReal`,

  that is, `μG(unitaryLevel c) / μC(C ∩ unitaryLevel c)`, a finite positive real number by the
  item `unitaryLevelUnitMass_pos_lt_top`.

  Proof: `twistedOrbitalIntegral_unit_of_coset` of
  [`UnitTwistedOrbitalCoset`](../../TraceFormula/UnitTwistedOrbitalCoset.md), for the trivial
  twist and the compact open subgroup `unitaryLevel c`. Its hypotheses are `y ∈ unitaryLevel c`
  (`mem_unitaryLevel_of_isIntegralRegular`) and the coset condition: every `x` with
  `x⁻¹ y x ∈ unitaryLevel c` lies in `C · unitaryLevel c`, which is
  `isTwistedCosetCondition_unitaryLevel` of
  [`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md). Under the coset condition the orbit
  function of the indicator on `C \ G₀(ℚ_p)` is the indicator of the image of the single double
  coset `C · unitaryLevel c`, whose `ν`-measure is the stated quotient.

## Scope

Regularity of `μG` is not assumed separately: it follows from the Haar property on the locally
compact, second countable group `G₀(ℚ_p)`. The Borel structures on `C` and `LeftQuotient C`, and
regularity and right invariance of `μC`, are hypotheses. Ramified primes and elements whose
reduction is not regular are not covered. The module does not compare the value with an orbital
integral on another group.

## Origin

That the orbital integral of the unit of the Hecke algebra at an integral element with regular
reduction is the volume quotient `vol(K) / vol(C ∩ K)` is used throughout comparisons of trace
formulas at good places; its input is the coset condition of
[`PadicUnitaryChartCoset`](PadicUnitaryChartCoset.md), which rests on integral units of
unramified extensions of local fields being norms of integral units (Serre, *Local Fields*,
Chapter V, §2, Proposition 3 and its Corollary, printed p. 82, `serre-1979-local-fields`). The
specialization to `G₀(ℚ_p)` and `unitaryLevel c` is derived here for the Library.
