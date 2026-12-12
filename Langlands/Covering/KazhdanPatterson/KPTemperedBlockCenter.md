# Unitary central characters of the factors

For the refinement argument in Zou, Lemma 3.19, `UnitBlocks` asks for a central
lift for each block of the degree power of its scalar uniformizer, with the
other blocks trivial in the projection. Each chosen lift must act by a scalar
of absolute value one (`ActsByUnit`).

`unitary_of_unitBlocks` proves that every irreducible factor of a metaplectic
tensor product with this property has unitary central character. The proof
uses `KPCoveredLeviScalarNorms` to compare the scalar on the tensor product
with the product of scalar norms in the factors. Two central lifts of the same
matrix differ by an element killed by the cover degree, so their character
values have equal norm. All factors away from the chosen block therefore
contribute one. On the chosen block the lift has determinant order equal to
the block rank times the cover degree. As in `KPCentralUnitarization`, the
smooth character norm is trivial on the compact kernel of determinant order.
Raising any central element to that positive integer power makes it equal to
a power of the chosen lift modulo this kernel. This gives unitarity everywhere.
