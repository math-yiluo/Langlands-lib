# Detecting powers on regular tori

`KPCommutatorData.regular_root` reduces a matrix question to a field question.
Suppose that, for every finite extension of the base field, a unit in the
left radical of `fieldPairing` is an $n$th power. Let $g$ be regular semisimple
in positive rank. If `adjusted g y` is trivial for every $y$ commuting with
$g$, then $g$ is an $n$th power in the general linear group.

This is a linear algebra consequence of `KPCommutatorData.blocks` and the
regular representation of the characteristic polynomial algebra.
`exists_basis_leftMulMatrix_root` realizes $g$ as multiplication by the
class of the indeterminate. Invertibility makes that class a unit.
`regularMatrixCentralizerAlgebra` supplies étaleness, so the algebra is a
finite product of fields. After numbering the factors, `conjugate_blocks`
transports the product of field bases back along the algebra isomorphism.
Its change of coordinates conjugates $g$ to the Levi embedding of the
multiplication matrices for the component units.

The adjusted commutator is invariant under simultaneous conjugation of
commuting arguments. In the new coordinates `root_of_blocks` tests the
hypothesis with multiplication by an arbitrary unit in just one factor
and the identity in all others. The block formula leaves precisely the
pairing in that factor. Apply the field hypothesis in each factor and
embed the multiplication matrices for the resulting roots together in
the Levi. Conjugating back gives the required matrix root.
