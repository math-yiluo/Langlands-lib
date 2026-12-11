# Orbital comparison on prescribed-slope parahoric order slices

`CyclicSlopeOrbitalComparisonStatement` compares a determinant-weighted
orbital integral at rank \(N=ers\) over a \(p\)-adic field with an
ordinary orbital integral at rank \(n=es\) over a second \(p\)-adic
field. The residue cardinalities are \(q\) and \(q^r\). The parahoric
block sizes on the first side are \(r\) times those on the second,
and the two determinant orders are \(krs\) and \(ks\). Both
integrals are evaluated using the compact germ expansions at the
common slope \(k/e\).

If the germ coefficients on the first side are \(z\) times the
corresponding ordinary coefficients, the first orbital integral is
the second multiplied by \(zq^{(N-n)krs/2}\).

`cyclicSlopeOrbitalComparison` first expands each integral by
`IsCyclicCompactGermExpansion`. The order-slice test is bi-invariant
under its column parahoric, which contains the standard Iwahori.
For the summand indexed by \(\beta\), the slope fixes the twisted
block orders at \(kr\beta_i\). Their sum is \(krs\).
`cyclicPartitionSlopeSliceSum` evaluates the resulting traces, and
`cyclicInducedSlopeSumScaling` compares them to the ordinary traces
with orders \(k\beta_i\). This gives a common factor independent of
\(\beta\), so the coefficient comparison yields the claimed identity.

The comparison packages the compact germ expansion and the scaled
parahoric trace calculation used in Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires*, III.4, V.11–V.12,
and VII.5.
