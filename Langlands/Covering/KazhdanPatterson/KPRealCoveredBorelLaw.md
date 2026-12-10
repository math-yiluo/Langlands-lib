# The real Borel law for covered intertwining integrals

`KPRealCoveredBorelLawStatement` concerns a central cover of the real general
linear group whose kernel is killed by a positive integer. An input invariant
under the canonical upper splitting is assumed to have absolutely convergent
inversion-coordinate integrals for every permutation, point and supplied
inverse Weyl lift. The resulting integrals retain upper invariance. A diagonal
lift acts by the input eigenvalue of its conjugate by the inverse Weyl lift,
multiplied by `kpRealInversionJacobian`.

The proof inducts on inversion length. In the identity case the integration
domain is the singleton with its mass-one measure. For a length-additive
product starting with an adjacent transposition, covered Fubini expresses the
integral as a simple integral of the shorter one. The simple Borel law applies
to the shorter integral and the partition of inversion coordinates gives the
product formula for the diagonal Jacobian.

These transformations are the real inversion-coordinate version of the
intertwining law in Kazhdan–Patterson, *Metaplectic forms* (1984),
Proposition I.2.3(a), printed pp. 62–63.
