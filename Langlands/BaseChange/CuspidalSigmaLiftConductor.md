# The conductor identity for a cuspidal sigma-lift

`Langlands.BaseChange.cuspidalSigmaLiftConductor` proves
`CuspidalSigmaLiftConductorStatement.{u, v, uV, uW}`. For the cyclic
extension and orbit product in the statement, the sum of the fixed-level
conductors of the norm-trivial twists of the lower supercuspidal is
`f · (s · a(Π₁) + (k + 1) · d)` in `WithTop ℕ`. Here `f` is the residue
degree, `d` is the different exponent, `s` is the number of orbit factors,
and `a` is `Conductor.firstFixedLevel`.

The proof applies `cuspidalSigmaLiftConductorFromGlobalization` with five
published theorems.

- `generalLinearSupercuspidalGlobalization` gives the lower cuspidal
  Hilbert summand with the prescribed supercuspidal local components.
- `generalLinearCuspidalSummandRealization` provides its realization by
  cuspidal forms.
- `cuspidalCyclicBaseChangeLiftAnyDegree` supplies the upper cuspidal
  presentation, the weak spectral comparison, and the distributional lift
  at the distinguished singleton fiber. It uses the regular trace formula
  comparison and the local character criterion.
- `cuspidalPairGlobalFunctionalEquation` supplies the completed
  Rankin–Selberg equations for the global comparison.
- `sigmaLiftUniqueness` identifies the distinguished upper representation
  up to isomorphism after transport and the unramified normalization twist.

The globalization reduction uses number fields in universe `0` and
transports the local data to and from their completions. The four local
universes of the conclusion remain independent.
[The globalization reduction](CuspidalSigmaLiftConductorFromGlobalization.md)

The weak-presentation argument uses a common finite-order Hecke twist,
trivial at the distinguished place. Spherical comparisons and highly
ramified local formulas match the grouped factors at the other finite
places. Root separation at the distinguished place lets the completed
equations isolate the local epsilon exponent. The conductor conversion
uses the residue degree to express both exponents with the same base and
the different exponent for the change of additive character under trace.
The rank-one branch uses the norm identity for characters.
[The weak-presentation reduction](CuspidalSigmaLiftConductorFromWeakPresentations.md)

The epsilon comparison is the case with trivial rank-one partner of
Arthur–Clozel, Chapter 1, Proposition 6.9(ii), printed pp. 60–61, with the
functional-equation argument on printed pp. 69–70. The retained edition
has literature ID `arthur-clozel-1989-base-change` and SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
