# Diagonal representatives and the normalized spherical Cartan basis

`CoverSphericalModel.normalizedCartanBasis` is the spherical Hecke basis
indexed by antitone exponent tuples with last coordinate zero. Its
function at \(b\) takes the half-modulus value of
\(\operatorname{diag}(\varpi^{n b_i})\) at the lifted representative.
This value is nonzero because each factor is the square root of the
absolute value of a nonzero ratio.

An arbitrary diagonal tuple is a tuple of uniformizer powers times
integral units. For a dominant tuple, the order-one normalization
\(\lvert\varpi^\ell\rvert=q^{-\ell}\) makes the exponent tuple antitone.
Subtracting its last exponent yields a normalized tuple and extracts
a common scalar power. The half modulus of a diagonal, including after
taking coordinatewise powers, is invariant under integral units and
common scalar factors.

The diagonal comparison applies to a diagonal homomorphism extending the
model's lattice map and sending unit tuples into the integral splitting.
`sphericalCosetFunction_exists_diagonal` moves the lattice coset function
to the prescribed diagonal through right integral invariance.
`sphericalCosetFunction_eq_smul_normalizedCartanFunction` compares it with
a normalized basis element. If the diagonal has common scalar power
\(\varpi^\ell\), evaluating the normalized basis element there introduces
\(\chi(t_C^\ell)^{-1}\). Multiplication by \(\chi(t_C^\ell)\) therefore
restores the prescribed value.

On the cover, `kpSphericalDiagonalLift` is the section on diagonal powers,
viewed as a homomorphism into the whole extension. The normalized integral
splitting agrees with this section on powers of integral diagonals.
The same agreement on scalar powers proves unramifiedness of the pulled-back
central character on the ordinary group.

These are the diagonal and normalization arguments for the basis
prescription in D. Kazhdan and S. J. Patterson,
*Towards a generalized Shimura correspondence*, Advances in Mathematics
60 (1986), 161–234, §3, Theorems 3.3(i) and 3.4.
