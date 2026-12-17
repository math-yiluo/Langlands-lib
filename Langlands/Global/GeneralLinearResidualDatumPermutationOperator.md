# Intertwiners for arbitrary permutations of the source blocks

`datumPermutationOperator F B w φ s` is the standard-family intertwining
operator at the block determinant parameter \(s\) for the permutation
sending source slot \(j\) to target slot \(w(j)\). It uses the ordinary
intertwining integral with the target parameter twist removed. No
normalization by an Euler factor is included.

The target shape is `B.permute w.symm` because the block in target slot
\(i\) came from \(w^{-1}i\). `datumBlockConjugation` transports the Levi
isomorphism of `isWeylConjugation_blockPermutation` through the explicit
block identifications with the standard family. `datumBlockRetraction`
uses the Levi decomposition of the target parabolic.
`datumPermutationParameter` gives the transported parameter \(s\circ w^{-1}\)
by `weylParameter_datumBlockParameter_permute`.

For a source function invariant on the left by the adelic radical and the
rational Levi, `datumPermutationOperator_eq` allows any representative of
the same Weyl class, with the same target index and a Levi retraction.
Indeed the quotient of the representatives belongs to the centralizer,
hence to the rational source Levi. The result follows from
`intertwiningOperator_eq_of_eq_mul_levi`.

For the identity permutation, the canonical lift has trivial Weyl class
by its action on the diagonal torus. The change of representative and
`intertwiningOperator_one_self` show that the operator returns the input.
For a slot permutation of a Gram term the block sizes agree in the two
orders. `DatumGramContour.datumPermutationOperator_eq_pointIntertwiner`
uses `weylOrder_class` to identify this operator with the pointwise Gram
term at every parameter, under the same invariance hypothesis. Allowing
different target shapes in the general definition makes it applicable
also to intermediate permutations of blocks of unequal sizes.
