# Cyclicity of the reduced dual for a Harris tuple

`CrystalPeriod.tuplePull` is pullback of the given order action on the integral Dieudonné module of the tuple. The comparison `tuplePull_tmul` follows by extending scalars from the Witt ring and using the tuple's rational action on the order.

`tuplePull_card` computes the number of basis vectors as twice the dimension of the dual Frobenius quotient. It uses the height of the abelian variety's divisible group on the integral side and the Lie comparison and prescribed relative dimension on the quotient side.

`tupleBoundaryGenerator` applies the split order calculation `boundaryGenerator`. It assumes the geometric and completed order charts, unramifiedness, the specified reduction of the base map, a duality isomorphism, and a rational period action with the indicated Frobenius and adjunction identities for the polarization. The integral perfect pairing comes from the prime-local polarization. The action on the dual Frobenius quotient is `tangentLieAction`, whose determinant is that of the Lie action. Thus the tuple's determinant condition gives the required multiplicities and the reduced dual in Witt basis coordinates has a cyclic vector for the order action.
