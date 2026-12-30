# Tempered Levi data with only general linear factors

The flag may end in a maximal isotropic space so that the Levi consists
entirely of general linear blocks. In this case the tensor factors can
be indexed directly by the blocks. This module gives the product version
of the factorization and parameter construction in
`ArchimedeanLeviBlockParameters`.

Let \(e\colon\prod_i G_i\to M\) be a topological group isomorphism for
a finite family of real reductive groups. Suppose that \(e^{-1}\)
projects the chosen maximal compact of \(M\) into the chosen maximal
compact of each factor. `exists_temperedProductModel` takes an
irreducible unitary representation of \(M\), tempered for a Haar measure
on its zero group. It constructs irreducible unitary factors tempered for
every Haar measure on their zero groups. `IsProductModel` expresses that
the pullback by \(e\), on the original Hilbert space, is their completed
tensor product in the sense of `HilbertRepresentation.IsTensorProduct`.

The proof uses surjectivity to preserve irreducibility under pullback,
then applies `exists_isTensorProduct_of_realReductive`. Irreducibility
gives nonzero factor spaces. Density of compact-finite vectors supplies a
nonzero such vector in each of the other factors, as required for
`isTempered_factor_of_tensorRealization` in `ArchimedeanLeviTempered`.
This last result deduces the integrability of each factor's coefficients
from that of the original representation.

For \(G_i=\mathrm{GL}_{n_i}(\mathbb R)\) or
\(G_i=\mathrm{GL}_{n_i}(\mathbb C)\), the two existence theorems
`exists_realProductParameter` and `exists_complexProductParameter`
apply `TemperedGLParameterStatement` to the resulting factors with
Haar measure on their zero groups. `exists_realMatrixParameter`
gives a bounded Weil matrix parameter in each real block.
`exists_glCharacterParameter` gives an ordered list of unitary Weil
characters in each complex block. The predicates `IsRealProductParameter`
and `IsComplexProductParameter` tie these choices to the factors of a
single tensor realization. They describe the block parameters before
embedding them into any ambient dual group.
