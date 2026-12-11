# Compact cyclic Steinberg trace on a parahoric order slice

Let \(N=rn>0\), let \(q\) be the residue cardinality, and let \(\kappa\) be
the determinant character with kernel given by order congruence modulo \(r\).
`cyclicJacquetCompactOrderSlice` evaluates the twisted trace of the cyclic
Steinberg induction on the single-slope cutoff of a full parahoric determinant
order slice. It assumes the additive Haar normalization on the ring of
integers, the group Haar normalization on the standard maximal compact, and
the intertwiner normalization on the column-parahoric fixed space. The
normalized Jacquet modules are admissible and of finite length, with twisted
character functions as in the compact Jacquet formula.

The sum ranges over standard Levi shapes \(B\), minimal double-coset
representatives for \(B\) and the test shape \(C\), and nonnegative block order
tuples \(k\) in the obtuse chamber with the prescribed total order. Each shape
has sign \((-1)^{\# B.\mathrm{cuts}}\). By
`CyclicOrderSliceTermSupport`, a term survives exactly when \(r\) divides
every \(B_i\) and \(k_i\), and each positive entry of the double-coset table
equals \(r\). Its weight is

\[
q^{\sum_i ((N-n)/2+b_i) k_i},
\qquad b_i=\sum_{l<i} B_l/r .
\]

The determinant character is trivial on the maximal compact because the
determinant there has order zero. The compact Jacquet formula therefore
expresses the trace using the parahoric tests on the Levi blocks with the
half-modulus weight. A Levi with an indivisible block contributes zero by
`cyclicJacquetTraceReduction`. For divisible block sizes, the normalized
Levi Haar measure is the product of the spherical Haar measures.
`cyclicJacquetBalancedNormalization` gives the block trace product for those
measures. The order representatives have the prescribed orders, so each
factor imposes the order divisibility and the table-entry condition. In a
surviving term, writing \(n_i=B_i/r\), the exponents on \(k_i\) from
the half modulus and the full block slice are \((N-B_i)/2\) and
\((B_i-n_i)/2\). The determinant-power cut contributes
\(-((n-n_i)/2-b_i)\). Adding them gives the displayed exponent.

This is the order-slice specialization of the compact trace computation in
Waldspurger's *Sur les intégrales orbitales tordues pour les groupes
linéaires*, using the Jacquet restriction in III.5 and the single-block trace
in V.12. The trace calculation in VIII.2 uses these ingredients for spherical
tests on the compact locus.
[Waldspurger, 1991, pp. 861–862, 878–880, 891–893](https://doi.org/10.4153/CJM-1991-049-5)
