# Connectedness of the Cartan centralizer of the complex Levi

`ParabolicPair.connectedSpace_complexLeviCartanCentralizer` proves
topological connectedness of the centralizer of a compact Cartan of
the identity component of the zero Levi inside the complex Levi.

The centralizer is the common zero locus in the complex Levi of the
linear commutator equations for the Cartan directions. The real and
imaginary parts of a complex coordinate polynomial are real polynomial
functions on the underlying real algebra. The density theorem in
`ParabolicLeviCartanDensity` therefore gives the same complex vanishing
ideal for the centralizer and for its identity component.

For any closed subgroup of the units, its identity component is the
closure of the exponential image of its real exponential Lie algebra.
The proof uses complex analytic curves obtained from these exponentials,
their products and left translates to apply the prime-ideal
criterion in `ComplexUnitZariskiClosure` to the identity component. The
locus of this prime ideal in the units is topologically connected by
`ComplexUnitZariskiClosure.connectedSpace_subgroup`. The equality of
vanishing ideals and the commutator equations identify this locus with
the Cartan centralizer.
