# Continuing products along a minimal gallery

This is a one-variable reduction for the length-additive products in
AGIKMS v3, §2.3, used in the normalization of §1.7 and Theorem 1.8.1.
The entries are the unnormalized same-Levi operators in `LeviExpansion`.

Let $A$ go from $P$ to $Q$ and $B$ from $Q$ to $R$, with respective
entire denominators $d,e$ that are not identically zero. For a flat
section $f$, write
$$
dAf=\sum_i a_i g_i,\qquad eBg_i=\sum_j b_{ij}v_{ij}
$$
where denominators are nonzero. `MeromorphicEntry.comp` gives
$$
ed\,BAf=\sum_{i,j}a_i b_{ij}v_{ij}.
$$
The number of terms in the second sum can depend on $i$. A finite
dependent sum indexes all terms and is reindexed by a finite ordinal.
The product denominator is independent of $f$. Near a point where
$d$ is nonzero, the isolated zeros principle for $e$ gives a point
where both are nonzero. The identity operator has denominator one.

`MeromorphicEntry.onDense` uses flat extensions at the source and the
Iwasawa decomposition at the target. The uniqueness theorem in
`EntryUniqueness` takes equality on a set accumulating at one point to
equality on a punctured neighborhood of every point, simultaneously for
all sections. The equality set is dense. It is open as well, since at
each of its points one can add back the center of the punctured
neighborhood.

`SameLeviFamily.AccumulatingProducts` assumes the chamber distance axioms
and the diagonal and length-additive identities on accumulating sets.
The two orientations of a split may use different accumulation points.
With flat pictures and meromorphic entries, `toGalleryProducts` gives
the dense open identities used by `GalleryAdjunction`. The initial
identities on convergence sets remain hypotheses. This continuation
argument does not give a formula for opposite products from additive ones.
