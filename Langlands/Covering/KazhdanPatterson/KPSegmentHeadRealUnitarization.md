# The unitarizing real determinant twist of a segment head

Let \(L\) be the head of the ascending induction of a positive-step
Kazhdan–Patterson cuspidal segment \(\Delta\). If the real determinant twist
of exponent \(t\) makes the base central character unitary, then the
real determinant twist of \(L\) of exponent \(t-\operatorname{avg}(\Delta)\)
is unitarizable. `KPSegment.headUnitarizingExponent` defines that exponent.
Here \(\operatorname{avg}(\Delta)\) is the arithmetic mean of the determinant
exponents of the members relative to the base.

The proof uses the head Jacquet formulas and the square-integrability
argument of Kaplan, Lapid and Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Proposition 7.2. The maximal Jacquet module
vanishes at cuts indivisible by the cuspidal rank. At the other cuts,
its terminal and initial segment heads give the terminal-first tensor in
`IsKPSegmentHead.hasStrictUnitaryKPJacquetSpectra_of_orderedCuts`.
Central unitarization supplies a real twist, and
`IsKPSegmentHead.unitary_twist_exponent_eq` identifies its exponent
as \(t-\operatorname{avg}(\Delta)\). The strict maximal Jacquet spectra
and admissibility and irreducibility of the twist give unitarizability
by `kpIsUnitarizable_of_strictMaximalJacquetSpectra`.
