# The Weyl quotient integral in plus and minus coordinates

Over a number field \(K\), fix a permutation \(v\) of the matrix indices.
The strict upper positions split into those that remain upper under \(v\)
and those that become lower. Multiplication in that order identifies the
product of the corresponding adelic pattern groups with the full upper
unitriangular group. `borelWeylQuotientProjection` sends a left coset of the
embedded \(K\)-points of the plus pattern to its adelic minus factor.

Assume the rational plus subgroup is discrete and the additive Haar
measure on the adeles gives the rational lattice covolume one. Equip each
pattern group with the product of copies of this Haar measure in its
allowed entries. The pattern factorization preserves the product of the
entry measures. For the left quotient, the product measure is restricted
in the plus factor to a fundamental domain for the rational plus subgroup.
Its mass is one, so `measurePreserving_borelWeylQuotientProjection` carries
the quotient measure to the minus entry measure. Thus
for a measurable function invariant under left multiplication by the
adelic plus subgroup, `integral_borelWeylQuotient` gives equality of the
Bochner integral on the rational plus quotient and the integral on the
adelic minus pattern.

The quotient by the rational plus subgroup is the formulation in
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*, II.1.6,
pp. 87–88. Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, §2.2, p. 191, integrate over the quotient by the full adelic plus
subgroup. For a left plus-invariant integrand, the rational plus quotient
contributes a fiber of mass one, so both integrals reduce to the same
integral on the adelic minus pattern. Those entries are the inversion-root
coordinates of Kazhdan–Patterson, *Metaplectic Forms*, II.1.
