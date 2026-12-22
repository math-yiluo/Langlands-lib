# Testing the extended Lie lattice in a lower basis

Let \(B\) be a smooth integral model over the integers of a valued field
\(F\), and let \(b\) be a basis of the rational Lie algebra identifying
its Lie lattice with \(\mathcal O_F^d\). Over a valued extension \(K/F\)
with compatible maps of integer rings, `lattice_baseChange_iff` identifies
membership in the Lie lattice of \(B_{\mathcal O_K}\) with integrality in
the natural coordinates `finiteCoordinatesOfBasis G b`. The identification
of the upper Lie algebra with the Lie algebra of \(G\) on \(K\) is
`kernelBaseChangeLinearEquiv`.

The proof uses the tensor product description of the Lie algebra to show
that the extended coordinates of a rational vector are the images of its
lower coordinates. Thus each extended basis vector has the corresponding
standard coordinate vector. Applying the coordinate equivalence to a sum
gives an expansion of every upper vector in the extended basis.

For the forward implication apply `induction_baseChange` from `ScalarLattice`.
Integrality of the coordinates is preserved by sums and holds on integral
multiples of extended lower lattice vectors. Conversely the extended
basis vectors lie in the upper lattice by `rationalExtension_mem`.
If the coordinates are integral, every term of the expansion belongs to
the upper lattice.
