# Finite-dimensional irreducibles of a finite product

`Langlands.finiteProductSplitAt` is the group isomorphism taking a tuple to its
value at a chosen index and its restriction to the complementary indices.
It lifts Mathlib's `Equiv.piSplitAt` using pointwise multiplication.

`Langlands.exists_finiteProductTensorEquiv` realizes a finite-dimensional
irreducible complex representation of a finite product of groups as a tensor
product of finite-dimensional irreducible representations of the factors.
It gives a linear equivalence from the indexed tensor product onto the original
space, under which the tensor product of the factor actions conjugates to the
original action. The theorem is algebraic and allows the empty product.

For two factors the proof chooses an irreducible subrepresentation of the
restriction to the first group. Schur's lemma over \(\mathbb C\) makes its
intertwining endomorphisms scalar. The evaluation and irreducibility lemmas in
`Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof` then
give the tensor equivalence with the multiplicity space, on which the second
group acts irreducibly. Splitting off one index at a time gives the general
case by induction on the size of the index set. The equivalence on indexed
tensors is checked on pure tensors using the two-factor evaluation
equivalence. For the empty product the group is trivial and the irreducible
space is one-dimensional.
