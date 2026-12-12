# Reduction of the unit orbital identity to integral matrices

`KPIntegralUnitIdentity` requires the orbital identity for the characteristic
function of \(\mathrm{GL}_r(\mathcal O_F)\) and its genuine counterpart on the
cover, at integral matrices whose \(n\)-th powers are regular semisimple.

`kpHeckeIntegralIdentity_unit_of_integralUnitFunctions` uses this identity to
compare the spherical unit orbital integrals of Kazhdan–Patterson,
*Towards a generalized Shimura correspondence* (1986), Corollary 5.4. The
argument assumes positive rank, characteristic zero, the arithmetic Hilbert
pairing or its inverse, the torus cocycle formula, a normalized integral
splitting, and compatible central characters.

If a scalar multiple of the matrix has an integral conjugate, regular
semisimplicity of the \(n\)-th power survives both operations. The
determinant-unit normalization identifies the integrals of the spherical and
integral test functions at that representative. Conjugation equivariance
transports the comparison to the scalar multiple. The two central
characters agree on the scalar and its corrected lift, so the scalar
transport gives the comparison at the original matrix. In even degree the
scalar transport uses the quadratic sign law on the regular-power locus.
When there is no integral scalar conjugate, the support lemma gives
vanishing of both integrands.
