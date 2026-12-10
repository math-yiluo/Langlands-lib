# The half-sum of roots on the complementary split component

Let \(P_0\) be a minimal pair and \(P\) the pair determined by a point \(H\)
in its closed positive chamber. `ParabolicPair.ZeroLeviRhoStatement` says
that the weighted half-sum of the positive roots of \(P_0\), evaluated at
a split vector with zero \(P\)-split projection, equals the half-sum in
the minimal pair of the zero Levi evaluated at the complementary vector.

The proof first decomposes the nilradical of \(P\) into the \(P_0\)-root
spaces with positive value at \(H\). The eigenspace decomposition for
\(\operatorname{ad} H\) identifies the roots in this sum. For a
complementary vector \(T\), its exponential lies in the zero Levi. In a
basis of \(P_0\)-root vectors in the nilradical, the determinant of its
adjoint action is
\(\exp(\sum_{\alpha(H)>0} \dim(\mathfrak g_\alpha)\alpha(T))\).
The square of this determinant is one, so the sum vanishes. The roots
with value zero at \(H\) lift from the minimal pair in the zero Levi
with the same root spaces and dimensions. Reindexing by that lift
identifies the remaining sum.

This is the normalization comparison for the complementary split
component in the estimate (4.14) in Langlands, *On the Classification
of Irreducible Representations of Real Algebraic Groups* (1973),
Lemma 4.10, UBC typeset p. 76.
