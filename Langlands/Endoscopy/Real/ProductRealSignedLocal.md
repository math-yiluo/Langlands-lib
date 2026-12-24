# The exact numerator on the identity component

For an elliptic Cartan with positive system $P$, `ComponentNumerator` records the scalar multiplying the alternating sum over the subgroup of the real Weyl group represented in the identity component of the norm-one subgroup. The equality holds on the regular part of the rho cover above that component. `ComponentNumerator.prescribed` forgets the value of a nonzero scalar.

`signed_of_restrictedFormula` assumes a genuine character with differential $\lambda$, a second positive system $Q$, and the restricted compact Cartan character formula for $\lambda$ and $Q$. It gives the scalar `identityComponentCartanNumeratorSign P Q hc`, namely
$$
(-1)^{(\dim\mathfrak p-\dim\mathfrak a)/2}(-1)^{|Q\setminus P|},
$$
where the dimensions refer to the identity component of the norm-one group and the exponent uses natural number division.

This is a refinement of the calculation in `EllipticCartanPrescribedNumerator`. As in `CartanIdentityComponentFormulaParameter`, identify the two restricted Cartan subalgebras by equality and compare the restriction maps on each vector. The compact formula at the identity Weyl element gives the differential of the seed after removing the rho shift. On the projected Cartan component every point has an exponential presentation, so the lifted seed agrees with the given genuine character there. The determinant on the restricted Cartan gives the same Weyl signature under the Weyl group equivalence. Multiplying the root product by the lifted rho factor changes the denominator by $(-1)^{|Q\setminus P|}$, which is its own inverse. Reindexing the compact Weyl sum now gives the stated coefficient without discarding either sign.
