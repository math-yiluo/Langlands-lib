# The unitary coefficient at the first power diagonal

For a local field with residue cardinality $q$, a uniformizer $\pi$ and a covering degree $n$, `CoverSphericalModel.rankTwoScale` is
$$
\frac{q}{q+1}\,\delta_B^{1/2}(\operatorname{diag}(\pi^n,1)).
$$
The normalization comes from the first Cartan mean. The scale is nonzero and fixed by complex conjugation.

`rankTwo_cartanCoefficient` applies to a rank-two model satisfying the spherical recursion with compact open lifted integral group. Suppose a unitary representation has integral fixed space spanned by a nonzero vector $x$. Assume there is a linear functional $p$ nonzero at $x$ for which $p(\rho(g)x)$ is semi-spherical and transforms on the left under the power lattice by $z$ times the lattice half modulus, with $z$ compatible with the central character. Then the normalized unitary coefficient at $t=t(e_0)$ is the scale times $z(e_0)+z(e_1)$.

Take the normal core of the Cartan stabilizer in the integral group. The sum of $\rho(\kappa(k)t)x$ over this finite quotient is fixed, since changing representatives introduces on the right an element of the lifted integral group. Thus the sum is a scalar multiple of $x$. Applying $p$, the uniqueness formula `eq_mul_sphericalVector` and `rankTwo_cartanMean` compute this scalar. Pairing instead with $x$ makes every summand equal by invariance of the form. Cancelling the quotient size and squared length gives the formula.

`rankTwoScale_bounds` deduces the bound by the reciprocal norm of the scale, and $d\overline{s}=s$ for a parameter sum $s$, whenever the scaled coefficient has norm at most one and satisfies the same symmetry for $d$.
