# Weyl permutations in Waldspurger V.6

The proof of Proposition V.6 uses two partitions of the \(r m\)
coordinates. The intervals \(\Delta_h\) have length \(m\), and the
intervals \(J_k\) have length \(r\). In zero-based row coordinates
\((h,k)\) denotes \(h m+k\). In zero-based column coordinates
\((k,h)\) denotes \(k r+h\). The subgroup \(W_L\) preserves the
intervals \(J_k\). The permutation \(v\) reverses each \(\Delta_h\),
and \(u\) sends row coordinates \((h,k)\) to column coordinates
\((m-1-k,h)\).

`CyclicSteinbergWeylSupportStatement` proves the permutation facts used
in the proof of V.6. If \(w\) increases on each interval \(\Delta_h\)
and two images in one row fall in the same \(J_k\), a pair of adjacent
positions in that row has images in a common \(J_k\). The products
\(w v\) for the row-increasing permutations with no such collision
are exactly the coset \(W_L u\). For any permutation \(a\) of the
rows preserving the position within each row, \(u a u^{-1}\in W_L\).
In V.6 this applies to the cyclic shift of the rows.

## Proof

The first column coordinate of \(w(h,k)\) is `imageColumn w h k`.
Points in an earlier column block precede every point of a later
block. Consequently, when \(w\) increases on a row, the column
coordinate is nondecreasing there. Strict increase at all adjacent
positions would imply injectivity. If injectivity fails, some adjacent
pair therefore has equal column coordinates.

In the absence of collisions, the column coordinate is a strictly
increasing self-map of \(\mathrm{Fin}\,m\). It fixes every point, so
the image of position \(k\) in each row lies in column block \(k\).
The formula for \(u\) now shows that \(w v u^{-1}\) preserves the
column blocks. Conversely, if \(w v=\ell u\) for \(\ell\in W_L\),
then \(w\) sends position \(k\) in each row to column block \(k\).
This gives both row increase and injectivity of the column coordinate.

On column coordinates, \(u a u^{-1}\) acts by
\((k,h)\mapsto(k,a(h))\). It preserves the first coordinate, as
required for membership in `columnWeylSubgroup`.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, proof of Proposition V 6, the
restriction to \(W_L u\) in formula (2) and the diagonal reindexing
(printed pp. 871–872). [Original paper](https://doi.org/10.4153/CJM-1991-049-5)
