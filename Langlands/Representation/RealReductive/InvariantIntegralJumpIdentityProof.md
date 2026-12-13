# The jump identity for a fixed Cayley transform

`Langlands.RealReductive.invariantIntegralJumpIdentity` proves
`InvariantIntegralJumpIdentityStatement` with independent ambient and
group universes. The point on the second cover, the normalized root
plane, the Cayley transform and the two limits are part of the given
data.

The formula is condition I3 of Bouaziz, *Intégrales orbitales sur les
groupes de Lie réductifs* (1994), §3.2, printed pp. 579–580, in the
normalization of the two ρ-covers. Compare Knapp, *Representation Theory
of Semisimple Groups* (1986), §XI.3, (11.36), printed p. 398, and §XI.4,
item (3), printed pp. 402–403. A nonzero scalar accounts for the chosen
measures and lifts.

The proof applies `invariantIntegralJumpIdentityReduction` to simultaneous
semiregular descent, the rank-one orbital profile calculation, regularity
of the invariant integral and compact approximation in the Schwartz
space. The page of `InvariantIntegralJumpIdentityReductionProof` gives
the detailed argument.

For regularity, `regularOrbitalIntegralTemperedReduction` combines the
orbital constant term formula, continuity of the constant term and the
elliptic orbital weight bound on each Levi subgroup. The resulting
tempered bound yields integrability of the orbital weight by
`regularOrbitalWeightIntegrableReduction`. The test function estimate
`compactCartanTestEstimate` gives the compact Cartan theorem via
`compactCartanInvariantIntegralOfTestEstimate`. This supplies both the
constant and the parametric cases, the latter by
`parametricCompactCartanInvariantIntegralOfConstant`.
Together with continuity of the constant term and reduction to a Levi
subgroup, these give `invariantIntegralRegularityReduction` all its inputs.

Descent fixes the relative scalar before any test, extension or word is
chosen. For a compactly supported test the local profiles express the
jump term and the scaled split integral by evaluating the same function
at opposite squared arguments. After differentiation, even and odd
coefficients occur. The chain rule preserves their pairing under each
letter `Y` on the original side and `∂(κY) + i Im α(Y) ∂(V')` on the
split side. At the wall the odd terms vanish and the common even
coefficient gives the asserted equality.

For a general Schwartz test the weight-zero bounds from regularity make
the derivative errors of compact approximation uniformly small on the
regular locus. They control both one-sided limits and the transformed
word on the given smooth extension. Taking limits preserves the scalar
chosen by descent.
