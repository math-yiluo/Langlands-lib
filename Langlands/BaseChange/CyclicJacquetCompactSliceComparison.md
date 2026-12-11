# Compact order-slice traces on two fields

Let \(K\) and \(L\) be \(p\)-adic fields of residue cardinalities \(q\) and \(q^r\),
with \(r>0\). Write \(N=rn\). Let \(\kappa\) be a continuous character of
\(K^\times\) whose kernel consists of the elements of order divisible by \(r\).
The additive measures give the integer rings volume one, and the group
measures give the standard maximal compact subgroups volume one.

`CyclicJacquetCompactSliceComparisonStatement` compares the compact trace of
the cyclic Steinberg induction on \(\mathrm{GL}_N(K)\) with the compact trace
of the length-one Steinberg induction on \(\mathrm{GL}_n(L)\). The cyclic
intertwiner fixes the column-parahoric invariants. Given a test shape of rank
\(n\) and an order \(k\geq 0\), the test on \(K\) multiplies the shape sizes
and the order by \(r\). The trace on \(K\) is the trace on \(L\) times
\(q^{(N-n)rk/2}\).

`cyclicJacquetCompactSlice_sum` supplies the Jacquet admissibility and finite
length for the irreducible cyclic Steinberg induction. The finite-length
character theorem supplies a locally integrable twisted character on each
Levi. The compact Jacquet formula then gives `cyclicOrderSliceSum`.
The comparison also applies this formula over \(L\) with trivial character,
cycle length one and identity intertwiner. In that case the twisted
distribution is the ordinary character distribution. The equality
`cyclicOrderSliceScaling` compares the two finite sums.

`compactSlopeCutoff_parahoricOrderSliceTest` uses the determinant-order
formula for the prescribed-slope cutoff. At the order of the prescribed
slope, the additional determinant cutoff fixes the order-slice test. This
identifies that cutoff of the test with its single-slope cutoff.

The comparison implements the order and rank scaling in Waldspurger's VIII.2
with the compact trace expressed by the alternating Jacquet formula.
[Waldspurger, 1991, pp. 891–893](https://doi.org/10.4153/CJM-1991-049-5)
