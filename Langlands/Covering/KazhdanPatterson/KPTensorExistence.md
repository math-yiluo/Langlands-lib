# Compatibility and existence of the metaplectic tensor product

The two theorems use the block cocycle comparison, local splittings, a countable coefficient
group killed by `e`, and irreducible genuine smooth block representations. The element
`e` is nonzero in the local field, so the determinant-power subgroups have finite index.

`centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct` starts with an element of
the ambient centre lying in the determinant-power subgroup. Its operator on the tensor
commutes with the irreducible external tensor representation of the product of the whole
block covers, by `coveredLeviBlockPowerTensor_conj`. If `f` is the nonzero intertwiner
into the proposed tensor product, `f` intertwines this operator with the scalar prescribed
by the central character. The range of the operator minus that scalar is invariant under the
whole-block action and lies in the proper kernel of `f`, so the difference is zero.

For `exists_isGenuineMetaplecticTensorProduct`, the block tensor has the same operators as the
restriction of the irreducible whole-block tensor to the product of the determinant-power block
covers. This subgroup has finite index, so the restriction is finitely generated over its
complex group algebra. A maximal proper subrepresentation of the restriction therefore exists
and transfers to the block tensor, giving an irreducible quotient. The quotient map transfers
smoothness, genuineness and the prescribed scalar action.
The determinant-power subgroup is second countable in the topology from the ambient local
splitting, and Schur's lemma in countable dimension applies to the quotient.

`exists_irreducible_coveredLeviCoinduction` extends the quotient to the product with the
ambient centre and then to a subgroup whose genuine coinduction is irreducible. A central
element acts on coinduced functions by right translation, which is left translation by
centrality and hence scalar by the equivariance of those functions. Extension by zero after
the quotient map gives an intertwiner from the block tensor into the power restriction of
the coinduction. Evaluation at the identity recovers the quotient map on each vector.

This irreducible quotient serves as the constituent selected in Mezo's Step 1. The central
extension and coinduction implement the subsequent steps of his construction.
[Mezo, §4, condition (4) and Steps 1–4](https://doi.org/10.2140/pjm.2004.215.85)
