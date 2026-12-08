# Compactness modulo a diagonal unitary centralizer

Let \(z\) be a diagonal point of the product signature-unitary group in
[UnitaryCartan](UnitaryCartan.md). In each factor, the equal entries of its
diagonal \(a\) partition the coordinate indices into spectral clusters.
For a nearby diagonal \(d\), require \(d_k\ne d_l\) whenever \(a_k\ne a_l\).
In particular, \(d\) can have repeated eigenvalues within a cluster.

The function `recombineSpectralClusters a d Y` evaluates

\[
\sum_{c\in \operatorname{im}(a)} c P_{a^{-1}(c)}(d,Y),
\]

where \(P_{a^{-1}(c)}\) is the polynomial cluster projection from
[SignatureSpectralCluster](../../Shimura/Unitary/SignatureSpectralCluster.md).
The formula is continuous under the separation condition, since the
denominators involve only pairs of indices in different clusters. For
\(Y=\operatorname{diag}(d)\) the sum is \(\operatorname{diag}(a)\).
Each polynomial evaluation commutes with conjugation, so applying the
formula to a conjugate of \(\operatorname{diag}(d)\) by \(g\) produces the
conjugate of \(\operatorname{diag}(a)\) by the same \(g\).

The polynomial with roots the distinct entries of all the diagonals of
\(z\) is separable and annihilates \(z\). The closed-orbit theorem in
[ClosedUnitaryOrbit](../../Shimura/Unitary/ClosedUnitaryOrbit.md) and the
orbit-map criterion in
[TwistedOrbitClosedEmbedding](../../TraceFormula/TwistedOrbitClosedEmbedding.md)
then identify the quotient by the centralizer of \(z\) with its closed
conjugacy orbit. Given compact sets of separated diagonals and conjugated
matrices, their product has compact image under the cluster formula.
The inverse image of that compact set under the closed embedding of
the quotient into the matrix space contains all the required conjugators
modulo the centralizer. This proves `exists_compact_unitary_cluster_conjugators`,
the compactness condition for local descent at a diagonal point.
