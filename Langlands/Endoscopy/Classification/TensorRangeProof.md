# Representing good summands and pairs in the smaller group

The theorem `tensorRange` proves [TensorRangeStatement](TensorRange.md). We work throughout with the given tensor coordinates, with presentations at every key, and with the complete reducibility and determinant hypotheses of that statement.

## A pairing for two different summands

Write $D=(c,d)$ for the conjugation data, so $c^2(g)=d^{-1}gd$ and $c(d)=d$. For two blocks $P,Q$ related by conjugate duality, first transport the second model to the same degree as the first. Its given intertwiner $A$ satisfies

$$P(c(g))^t A Q(g)=A.$$

For either sign $s$ put $B=s(AQ(d))^t$. Then $Q(c(g))^t B P(g)=B$. To see this, apply the equation for $A$ to $c^{-1}(g)$ and use $dc(g)=c^{-1}(g)d$. At $d$ the equation for $A$ gives $A^t=sBP(d)$. Thus

$$\begin{pmatrix}0&A\\ B&0\end{pmatrix}$$

is an invertible Gram matrix of parity $s$ on $P\oplus Q$. In the untwisted case taking determinants in the first equation shows that the two determinants multiply to one. These calculations use the matrix convention of Mok, §2.2, (2.2.6). They extend the equal-block construction of `Parameter.HyperbolicPair` to arbitrary dual pairs.

## The sum and its determinant

`Realizes` records the matrix parity, the sum of traces and the product of determinants for an actual bounded representative of the indicated degree. Start with the zero representation. Use the given parity for a good block, and the preceding Gram matrix for a pair. The block diagonal sum preserves all three requirements. Induction on the good multiset and on one half of the pairs gives the desired representative in the Weil coordinates of the reference key.

Apply the same construction to the entire multiset of the reference key. The trace presentation holds for any representative of that key by conjugacy. Semisimplicity and equality of characters identify the direct sum with a representative satisfying `Index.Fits`. The intertwining equation then yields equality of determinants. On an ordinary tower the comparison with the catalogue transfers the prescribed determinant to the desired sum. Surjectivity of the map to the character argument group detects the determinant of the empty multiset and cancellation of pairs. If the reference group is even orthogonal and the catalogue determinant is trivial, a nontrivial discriminant would contradict this comparison at a Weil element where the quadratic character is nontrivial.

## Changing rank and recovering the multiset

A change of rank in the given family preserves the block sign. `Carries` expresses the matrix parity, determinant condition and a test of the trace in ground Weil coordinates with the desired degree and sign as free arguments. The predicate depends only on the family. Use the trace test at every matching Weil element of the destination index. `TensorCatalog.trace_ground` verifies this test, so one gets the character sum in the smaller group. For unitary degree zero the full parameter satisfies its sign condition because every matrix on the zero space is equal.

The resulting class and its proof of `Fits` give a key. Its presentation and the constructed character sum agree. To recover the multiset, encode each occurrence by one finitely supported basis vector. Linear independence of the block characters gives equality of the two coefficient vectors and hence of the natural multiplicities. This proves the range assertion. The remaining compatibility fields follow from the tensor catalogue and the determinant calculation. Finally, fixedness of good blocks and [the paired remainder criterion](PairedRemainder.md) give `PairRemoval` at every key.
