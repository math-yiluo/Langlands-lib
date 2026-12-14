# Coordinates for the Iwasawa part of a spherical Hecke sum

In the abstract `CoverSphericalModel`, write $Q=E/(\operatorname{im}\kappa\cdot\operatorname{im}\zeta)$ and fix an integer $l$. `RadicalExpansion` asserts that a finite set of cosets admits representatives $t(B(q))n_U(u(q))$ with last exponent $l$ and gives the expansion

$$
\lambda_\omega(\phi)=\sum_q \phi(t(B(q))n_U(u(q)))\,\omega(B(q))
$$

for every lattice character with the specified central value. On each slice $b$ with last coordinate $l$, the terms with $B(q)=b$ cover all points where $u\mapsto\phi(t(b)n_U(u))$ is nonzero, up to right multiplication by integral unipotents.

This is a consequence of the abstract spherical vector formula in `KPSphericalModel` and the translate sum in `KPSphericalEigenvalue`. The theorem `radicalExpansion` assumes a spherical Hecke function with finite support on the quotient. It keeps precisely the cosets whose chosen representatives lie in that support and have Iwasawa form. The other summands vanish. Translating the lattice by a constant changes the lift by an element of the central image. Conjugation moves the unipotent to the right of the translated torus element. Projection and uniqueness of Iwasawa exponents show that the lattice point is unique once its last coordinate is fixed. With this exponent fixed, two representatives give the same coset precisely when the quotient of their unipotents is integral, by `mem_integral_of_unipotent_eq_scalar_mul` and the agreement of the splittings on integral unipotents.

The product of the function and the spherical vector depends only on the coset. At the new representative the vector is the lattice character. Applying this same product identity to one character from `SphericalLattice.withCenter` shows that every nonzero point on a slice belongs to a retained coset.
