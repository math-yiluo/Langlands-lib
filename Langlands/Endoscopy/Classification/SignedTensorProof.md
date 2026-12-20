# Composition and intertwining on the signed tensor

`signedTensor` proves the [signed tensor statement](SignedTensor.md). By
`PiTensorProduct.induction_on` it suffices for each identity to consider scalar
multiples of pure tensors and sums. Linearity deals with the scalar and sum
steps.

The lemma `action_tprod` first evaluates the reindexing equivalence and then
the tensor of the entry equivalences. After eliminating the label equality,
each entry uses either the identity or the chosen twist according to its
sign. The identity signed permutation therefore fixes a pure tensor.

For composition, the source of the final entry $j$ is
$\tau^{-1}(\sigma^{-1}j)$. `entry_add` eliminates both label equalities and
uses `Tempered.flipBy_flipBy` for the involution at $d(j)$. This adds the
outer sign at $j$ to the inner sign at $\sigma^{-1}j$. Equality of the
entry functions gives equality of the tensors.

For equivariance, `FiniteTensor.external_tprod` evaluates the representation
on each pure tensor. After transport, the zero sign gives the same expression
on both sides, and the nonzero sign gives the assumed intertwiner identity at
$d(j)$. This proves `entry_intertwine` and hence the tensor identity.

The signed permutations in AGIKMS §1.10, pp. 29–30, put the flips to the
left of the permutation. This accounts for the destination sign in the
composition rule. Only the twists on vector spaces must be involutive at
the labels that occur. The functions on group elements enter through the
intertwining hypothesis alone. The residual factor and the trace
normalization of the paired operator are separate from this computation.
