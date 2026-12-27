# A common real Weil action on the rotation planes

Use `CircleCocycle.res` on each plane, with the two axes listed in the order of `twoDimensionalAction`. Write $J$ for `axisForm`, $D$ for `axisDiagonal` and $b_i$ for the circle cocycles. For $w=zj^a$ with $a=0,1$, `weilAction` is the continuous matrix representation
\[
   w\longmapsto D\big((b_i.\mathrm{res}(z))_i\big)J^a.
\]
In particular `weilAction_j` exchanges all paired axes. This uses the normalized plane model of `ProductRealTorusLift`, where the character on each plane takes $-1$ to $1$ and complex conjugation inverts its value.

`axisPairs` groups the axis coordinates of the vector. By the two character identities, `weilMatrix_action` identifies the action on each pair with `twoDimensionalAction`. The group law follows on all vectors. Continuity follows separately on the two clopen parity classes. The diagonal matrix preserves $J$, as does the symmetric involution $J$ itself. Reindexing $J$ into two-by-two exchange blocks gives determinant $(-1)^r$ for $r$ planes. Thus `det_weilAction` gives `realMark` of this sign.

For plane signs $u$, `assemble_weilAction` realizes the matrix at $w$ by assembling the two actions at that same $w$, each on the restriction of the cocycles to its block. This follows by assembling the diagonal matrices and the exchange matrices separately. In particular the action commutes with `signElement u`. The block determinants use the respective numbers of planes, so the isometries need not have determinant one on the odd coset.
