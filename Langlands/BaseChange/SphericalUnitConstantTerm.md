# The constant term of the spherical unit

`SphericalUnitConstantTermStatement` concerns a canonical \(p\)-adic
field, a positive general linear rank and a block shape of that rank.
The normalized ordinary parabolic constant term of the spherical unit
is the characteristic function of the product of the integral
subgroups on the standard Levi.

The spherical Haar measure gives the integral subgroup mass one, so
the unit is its characteristic function. The spherical constant-term
formula integrates the value on \(yu\) against the normalized Haar
measure on the radical, multiplied by the half modulus at the Levi
point \(y\). By `leviEmbedding_mul_mem_integralGL_iff`, the product
\(yu\) is integral precisely when the Levi blocks and the radical
point are integral. The integral is zero when a block of \(y\) is
outside its integral subgroup. When all blocks are integral, the
block determinant norms are one, so the half modulus is one. The
integral then equals the mass of the integral radical, which is one.

This gives the unit-preserving constant-term operation used in
Henniart–Herb, *Automorphic Induction for GL(n)* (1995), §7.8, p. 171,
with the spherical unit and the actual normalized radical measure.
