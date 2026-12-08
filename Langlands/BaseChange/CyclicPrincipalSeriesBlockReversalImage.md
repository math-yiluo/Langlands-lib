# Weyl image of block reversal

Partition the ordered index set into consecutive rows, and let \(v\)
reverse each row. Suppose the inducing parameters satisfy the consecutive
ratio \(z_{k+1}=qz_k\) within each row. With the usual regularity
conditions, the coordinate image of the Weyl intertwiner for \(v\) is
the span of the normalized vectors \(e_w\) for which \(w\) decreases
on each row.

An adjacent transposition of values from different rows preserves the
decreasing condition. If those values occur in the same row of a
decreasing permutation, their original positions are consecutive.
The ratio at those positions makes the off-diagonal simple coefficient
zero, so the span is stable under every finite simple operator.

For any decreasing permutation \(w\ne v\), the permutation \(wv^{-1}\)
increases on each row. An adjacent left descent of \(wv^{-1}\) must
therefore cross rows. It is also a left descent of \(w\), since \(v\)
preserves the rows. The reflected index is still decreasing in every
row and has smaller inversion count. Its transition to \(w\) is a left
ascent, so regularity makes the coefficient nonzero. The image criterion
for the finite simple operators now gives the claimed span.

Taking \(w=uv\) with \(u\) increasing in each row gives the indexing of
the basis in Waldspurger, *Sur les intégrales orbitales tordues pour les
groupes linéaires, un lemme fondamental*, V.5, block reversal image,
printed p. 870.
