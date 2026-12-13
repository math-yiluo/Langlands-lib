# Euler factors of the local special unitary order

`centerResidueSign` is the quadratic residue sign for the centre over
its fixed field. The product over all places above one rational place
is `kernelEulerVolume`.

The grouped product converges to a positive number on every set of
rational finite places by `hasProd_pos_specialUnitaryEulerVolume_above`,
since each sign has absolute value one.

For an involution of the second kind and positive matrix size,
`eventually_normalizedResidueOrder_eq_kernelEulerVolume` proves that at all
but finitely many places every completed Hermitian order chart has this
normalized residue order. The proof discards ramified places of the fixed
field over the rationals and places lacking a unit difference in the
completed integral tensor. The inclusion into the special fibre preserves
the unit difference. The map `completedTensorResidueEquiv` intertwines the
involutions on integer classes by `apply_center_eq_conjugation`. The result
then follows from `normalizedFiniteGroupOrder_intermediateResidue` and
the identification of the completed residue cardinality with the ideal norm.
