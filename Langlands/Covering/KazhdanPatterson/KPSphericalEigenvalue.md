# Spherical eigenvalues of Hecke operators

This is the eigenvalue construction underlying the use of spherical functions in
Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), §3.
It applies to `CoverSphericalModel`, so the same proof covers the ordinary and
covered groups. The lattice character $\omega$ includes any modulus factor.
Its value on the constant vector of ones must agree with the central character
on the model's lift of the scalar uniformizer power.

For the spherical vector $f_\omega$, `sphericalEigenvalue` is the value at the
identity of the right Hecke action. Thus it is the sum of
$\varphi(x)f_\omega(x)$ over the quotient by the compact subgroup times the
specified central image. The opposite central transformation rules make the
summand independent of the representative.

The vector takes value one at the identity. The right Hecke action preserves
right invariance and central equivariance. Left invariance by the upper
unipotent and integral diagonal subgroups, and left covariance by the lattice,
pass through the sum term by term. Uniqueness in `eq_mul_sphericalVector` then
gives `sphericalHeckeAction_sphericalVector` at every group element.

For a compact open integral image in a topological group, finite support on the
quotient proves additivity. Homogeneity follows by pulling out a scalar.
Finally `sphericalEigenvalue_convolution` uses the composition formula for the
action, replaces the inner translate sum by its scalar times the vector, and
extracts the scalar from the outer sum.
