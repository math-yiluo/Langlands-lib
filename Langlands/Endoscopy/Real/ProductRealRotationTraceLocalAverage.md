# Ordinary trace averages with a fixed local test

On an open subset $S$ of the norm-one subgroup, let $c$ be a continuous scalar. `unitPairingTests` consists of smooth tests supported in $S$ whose integral against $c$ is one. For an inner type group, a locally finite measure and $c$ nonzero modulo almost everywhere equality on $S$, `unitPairingTests_nonempty` obtains such a test by rescaling the output of `exists_sliceTest_ne_zero`.

Fix one such test $k$, an oriented discrete series class, a nonzero vector $x$ and a continuous involution action as in `traceAverage`. Assume Haar measure, the connected-real-points and compact Cartan hypotheses, and the existence of one unitary lift. Write $A(f,g)$ for the scaled ordinary trace average. The condition `MatchesLocalAverage` requires that $A(k,\cdot)$ have a global density on all tests and that
$$
A(k,f)=\int f c
$$
for tests supported in $S$. Only the second condition specifies values of the average.

`matchesLocalAverage_iff` proves that these conditions are equivalent to existence of a unique lift with trace restriction $c$ on $S$. For such a lift its negative trace evaluates to one on $k$, so `traceAverage_eq` identifies $A(k,\cdot)$ with that trace. Conversely the local condition gives $A(k,k)=1$. Factoring the ordinary average using any initial lift then gives $A(f,g)=A(k,f) A(k,g)$ on all tests. By `existsUnique_traceAverage_iff` a lift has the trace $A(k,\cdot)$. Apply `hasTraceRestriction_iff_sliceTests` to recover its prescribed restriction. Every lift with this restriction has the same trace on all tests and hence coincides with it by injectivity. This is a reduction and does not evaluate the ordinary average.
