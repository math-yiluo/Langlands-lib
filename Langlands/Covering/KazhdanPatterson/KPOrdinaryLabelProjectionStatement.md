# Ordinary label projection

For a family $A$ of pairwise orthogonal irreducible subrepresentations of a norm-preserving group action on a complex Hilbert space, assign any real label $d(P)$ to each summand. The ordinary label space at $a$ is the closed sum of the summands with $d(P)=a$. This definition allows both repeated labels and an empty fibre.

`KPOrdinaryLabelProjectionStatement` says that the orthogonal projection $M$ onto this space commutes with the group action. If the compression of $T$ to the full closed sum $D$ of the family is trace class, then so is the compression of $TM$. For $P\in A$ the diagonal weight of $(r X) B M$ is $r$ times the weight of $X B$ when $d(P)=a$, and zero otherwise. Here the weight is `kpDiscreteTraceWeight`, the chosen-basis trace of a compression. The weight identity by itself needs no trace class hypothesis.

This is the Hilbert space calculation behind restricting ordinary trace tests to one label. It uses invariance of closed sums and the trace class ideal property. The factor $r$ allows a finite test operator to carry its change of Haar normalization.
