# Normalized coefficients and elliptic averages

For a representation $\pi$ of $E$ and a measure $\mu$ on $E/Z(E)$,
`IsKPNormalizedCoefficient` means that the function has the form
$$
f(g)=d\,\overline{\ell(\pi(g)v)},\qquad \ell(v)=1,
$$
where $\ell$ is in the smooth dual and $d$ is a central formal degree
relative to $\mu$. This packages `ellipticTestCoefficient` with the
normalizations needed for `HasKPEllipticCharacterAverage`.
The function is continuous for admissible representations and transforms
by the inverse scalar whenever a group element acts by a unitary scalar.

For the general linear group over a nonarchimedean local field and for a
locally split finite central cover by roots of unity of order prime to the
field characteristic, irreducible square-integrable representations admit
such functions for each Haar measure on the central quotient. This uses
`exists_isCentralFormalDegree` or `exists_kpCentralFormalDegree` together
with separation by smooth dual vectors.

In characteristic zero and positive rank the ordinary elliptic average is
the conjugate character wherever the character has a value. The proof
conjugates the integral in `ellipticOrbitalCoefficient` and cancels the
formal degree. The normalized coefficient has zero regular nonelliptic
orbital integrals because `squareIntegrableCoefficientConstantTerm` gives
zero two-block constant terms, a property preserved by conjugation and
scalar multiplication. `twoBlockConstantTermOrbitalVanishing` then applies,
followed by the change from compatible to arbitrary regular invariant
quotient measures.

For a genuine square-integrable representation of the cover the analogous
elliptic average follows from `integral_ellipticTestCoefficient_centralConj`
using the local bounds and continuity from `KPCoefficientDecay`. At good
regular nonelliptic elements, `hasZeroKPNonellipticOrbits_of_squareIntegrable`
and `HasZeroKPNonellipticOrbits.vanishing` give vanishing on the ordinary
centralizer quotient. The orbital integrals here use the Library's total
Bochner convention.
