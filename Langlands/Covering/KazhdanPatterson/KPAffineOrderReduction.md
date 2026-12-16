# Normalizing a matrix into the Iwahori order

`kpAffineOrderReduction` proves `KPAffineOrderReductionStatement`. Let $F$
be a valued field with a uniformizing element $\varpi$ in the sense of
`GeneralLinear.Iwasawa.IsUniformizingElement`. Let $R$ be the cyclic
rotation `kpAffineRotation` in rank $m+1$. Given any invertible matrix
$g$, there are $z\in F^\times$ and $k\in\mathbb N$ such that
$R^{-k}zg$ has integral entries, strictly small entries below the diagonal
and at least one diagonal entry of nonzero residue. Thus it belongs to
the Iwahori order outside its radical.

## Proof

First scale by the uniformizer divided by an entry of largest absolute
value. This makes all entries strictly small. The proof also treats a
zero maximum directly by taking $z=1$.

Suppose that each inverse rotation multiple in the order has zero
diagonal residues. Such a matrix is in the radical. Left multiplication
by $R^{-1}$ moves each row down one and sends the last row divided by
$\varpi$ to the first. This puts a matrix in the radical back in the
order, so all the successive multiples are integral. Their determinants
therefore have absolute value at most one by
`BaseChange.IwahoriSliceTrace.val_det_le_one`. But each inverse rotation
multiplies the determinant by an inverse signed uniformizer. Writing the
absolute value of the first determinant as an integral power of the
absolute value of $\varpi$ gives a contradiction after sufficiently many
steps.

The internal reduction is designed for studying affine characters.
Scalar multiplication and cyclic rotation suffice to expose a nonzero
diagonal residue without choosing a double coset decomposition.
