# Integrability of the open-chamber Harish-Chandra weight

`oppositeRadicalXiIntegrable` proves `OppositeRadicalXiIntegrableStatement`.
It applies to any Iwasawa coordinates of \(P\)'s zero Levi and any Haar
measure on the opposite radical of \(P\).

Write \(H_P\) for the split coordinate and let \(\eta\) be the open-chamber
parameter. Choose a minimal refinement \(S\) of \(P\).
`OppositeDominantWeights` supplies a positive \(\varepsilon\) for which the
refined trace-dual weight of \(\eta-\varepsilon\rho_P\) is dominant.
Conjugating an opposite radical element along the regular split ray gives a
nonincreasing trace pairing with the refined split coordinate. The limit at
infinity is the pairing at the identity, which is zero. Evaluating at time
zero and projecting to \(P\)'s split part gives
\[
\varepsilon\rho_P(H_P(\bar n))\leq\eta(H_P(\bar n)).
\]

`ParabolicPair.integrable_oppositeXiWeight` gives integrability for the
parameter \(\varepsilon\rho_P\) and the Iwasawa coordinates from the
refinement. Haar uniqueness transfers the result to the given measure.
`RealReductiveGroup.sphericalXi_eq_of_iwasawaCoordinates` identifies the
spherical factor for the given coordinates with the refinement's spherical
factor. The requested weight is therefore the continuous refinement weight
times
\(\exp(\varepsilon\rho_P(H_P(\bar n))-\eta(H_P(\bar n)))\).
This factor is continuous and belongs to \((0,1]\), so the integrable
refinement weight dominates the requested weight in absolute value.

The majorant is the open-chamber integral of Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), Lemma IV.4.2, printed p. 84. Inversion
converts their left-covariant formula to the right-covariant convention
here. The shifted estimate implements the decay used in Wallach,
*Real Reductive Groups I* (1988), Theorem 4.5.6, printed p. 129, and
Lemma 5.3.1(1), printed p. 144.
