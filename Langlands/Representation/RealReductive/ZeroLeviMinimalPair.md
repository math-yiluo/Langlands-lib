# A minimal pair of the zero Levi

Let \(P_0\) be a minimal pair whose split part \(\mathfrak a_0\) contains the split part
\(\mathfrak a\) of \(P\). The minimal split part in the zero Levi is
\(\mathfrak a_0\cap\ker(\operatorname{splitProj}_P)\). Its regular element is the
projection of the regular element of \(P_0\) onto this complement.
This is the decomposition of the minimal split component used in Langlands,
*On the Classification of Irreducible Representations of Real Algebraic Groups*,
Lemma 4.10, UBC typeset p. 76.

The zero Levi Lie algebra consists of the vectors of the Levi Lie algebra on which
the split projection vanishes. Each Levi vector commutes with the part removed by
the projection. The centralizer tests for maximality and regularity can therefore
be reduced to the corresponding tests for \(P_0\).

`rootSpace_zeroLeviMinimalPair` identifies the root space of a nonzero form on
the complementary split part with the ambient root space for its lift along the
projection. In the reverse direction, a lifted root vector centralizes the split
part of \(P\). Invariance of the trace form pairs that vector trivially with
\(\mathfrak a_0\), since a split vector with nonzero root value commutes with
\(\mathfrak a_0\). This places the root vector in the zero Levi Lie algebra.

`zeroLeviMinimalPositiveRoots` shows that the lifts are exactly the positive roots
of \(P_0\) vanishing on the regular element of \(P\). A nonzero vector in such a
root space centralizes all of \(\mathfrak a\) by regularity, so its root vanishes
on all of \(\mathfrak a\) and factors through the projection. Evaluation on the
projected regular element preserves the sign.
