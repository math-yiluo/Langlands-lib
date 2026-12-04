# Closed irreducible summands and their finite local occurrences

`subrepresentationOfIrreducible` bundles a submodule satisfying
`Langlands.Analysis.IsIrreducibleSubrepresentation` with its invariance proof.
`isClosedIrreducible_subrepresentationOfIrreducible` applies the closed subspace
criterion to the underlying submodule of any bundled subrepresentation.

`exists_localIntertwiningMap_of_range_le` converts a nonzero equivariant map
from an irreducible local factor into the ambient representation to an
injective intertwiner into the summand containing its range. Schur's lemma
gives injectivity in the ambient space. Restricting the codomain to the summand
preserves equivariance and injectivity.
