# Signs of sums of conjugation-stable roots

Let $z_1,\ldots,z_r$ be distinct complex numbers permuted by complex
conjugation, with $z_i+z_j\ne0$ for $i\ne j$. Put
$$
D_i=\prod_{j\ne i}(z_i+z_j),\qquad
R=\prod_{i<j}(z_i+z_j).
$$
Write $s$ for `kpTraceRealSign`. The identity `kpTraceRealRootSign_eq`
expresses
$$
\left(\prod_{i:\ z_i\text{ real and negative}} s(\Re D_i)\right)s(\Re R)
$$
as `kpTraceRealRootSign z`. This is the product over $i<j$ of
`kpTraceRealPairSign` with the following values.

* Two negative real roots give $-1$.
* A nonreal conjugate pair gives $s(\Re z_i)$. Its real part cannot
  vanish by the hypothesis on pairwise sums.
* All other pairs give $1$.

The expression on the left is motivated by `kpTraceFieldSign_real`
and the split forms of `kpStarSecondEntry` and `kpRootSumDiscriminant`.
The calculation here only assumes the stated properties of the roots.

## Proof

`kpTraceRealSign_prod` handles a finite product of nonzero factors
indexed by an involution that conjugates their values. Induct on the
size of a stable set, removing one fixed index or the two indices of a
nontrivial orbit. In the latter case the removed product is a positive
squared norm. Only fixed indices contribute to the sign.

For $D_i$ with $z_i$ negative real, this keeps just the real $z_j$.
For $R$, `KPIndexPair.mapInj` applies the involution to both indices
and sorts them again. Its fixed pairs consist of two real roots or
two roots exchanged by conjugation. Regroup the ordered off-diagonal
factors from the $D_i$ by unordered pair, using the index swap below
the diagonal. A mixed real pair occurs twice with identical sign.
Two negative real roots give three negative factors. The only nonreal
contribution is the sum of a conjugate pair, twice its real part.
