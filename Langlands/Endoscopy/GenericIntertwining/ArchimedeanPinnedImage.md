# Signed Weil parameters in pinned block coordinates

The general linear factors in the Levi description of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §§1.7 and 2.5, can be permuted, dualized and twisted. For the
split action on these blocks the pinned change of basis on a negative
block is a signed antidiagonal. This module compares that convention
with the Weil matrices from `ArchimedeanGLSigned` and the reindexing
in `ArchimedeanRealLeviPermutation` and `ArchimedeanComplexLeviPermutation`.

In `ClassicalForm.PinnedBlocks`, `power d t r` is the tuple with scalar
$r^{it_j}$ in target block $j$. The applications take $r$ to be the
positive Weil norm. `power_commute` proves centrality in the product.
For two families of block values $x,y$, `IsPinnedImage` says there
is a single tuple $u$ in the target product such that
\[
  y(g)=\operatorname{power}(d,t,r(g))\,u\,B(x(g))\,u^{-1}
\]
for every $g$. Here $B$ acts by `BlockMap.act` with the identity
field automorphism. This comparison concerns the GL coordinates,
without a residual parameter or a hypothesis on the ambient group.

`unpin_matrix` removes the signed antidiagonal on negative blocks
by `complex_unpins` and recovers the ordinary inverse transpose.
For `real_image`, transporting evaluation through the permutation
of equal-width blocks now gives the assertion from `IsSignedImage`,
with $u$ the inverse tuple of signed antidiagonals and identities.
For `complex_image`, the starting matrices are diagonal, so their
inverses are fixed by transpose. The inverse character convention
also reverses the character order. `glParameter_signedCharacters`
supplies a constant change of basis for this reordering, which is
composed with the preceding $u$. The complex comparison uses no
field conjugation and uses the squared modulus for the Weil norm.
