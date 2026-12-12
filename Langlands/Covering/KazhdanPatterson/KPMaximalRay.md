# The maximal Jacquet ray for a square-integrable representation

For an endomorphism $A$ of a complex vector space, `HasUnitDiscSpectrum A` means that every eigenvalue has absolute value at most one. This is a condition on actual eigenvectors, with no topology on the vector space. `HasUnitDiscSpectrum.of_equiv` transports the condition along a representation equivalence.

For a maximal cut let $z$ be `kpLeviPrefixUniformizerPower` on the first block, and let $q$ denote the inverse half modulus at $z$. The projection is contracting on the radical. To prove $|q|>1$, choose a nonidentity radical element and a compact open subgroup with Iwahori decomposition excluding it. If the contraction index were one, every radical element contracted into the subgroup could be pulled back one step at a time inside the subgroup. Exhaustion would force the excluded element to belong to it. Now `norm_closedInverseHalfCharacter_sq` identifies the index with $|q|^2$.

`maximal_unitDisc_of_squareIntegrable` takes an eigenvector of eigenvalue $a$ on the normalized Jacquet module to a coinvariant vector of ordinary eigenvalue $q^{-1}a$. Choose an Iwahori subgroup small enough that its Levi part fixes the vector. Uniqueness of the opposite radical, Levi and radical decomposition follows from the semidirect decomposition and trivial intersection of the opposite radical with the parabolic. The latter follows by projection to the linear group. Applying `iwahoriIndex_mul_enorm_sq_lt_one` with both contracting elements equal to $z$ gives

$$|q|^2 |q^{-1}a|^2 < 1.$$

Here admissibility gives finite dimensionality of fixed vectors, and square integrability supplies the coefficient bound on the central quotient. Cancellation yields the closed disc condition used below.
