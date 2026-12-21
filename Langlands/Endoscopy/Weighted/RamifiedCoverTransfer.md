# The integral torus on the common representatives

`PinnedLieTarget.multiplier` is the character of the integral points of the ambient pinned torus from [the covering Lie calculation](DiagramLieCoverIntegral.md). For an integral torus chart and the prescribed first roots, nontrivial barred inertia on the finite splitting field makes this character nontrivial.

## One permutation for the family

Fix the face of a pinned covering Levi in the adjoint group. For any list of rational orbit representatives of the stable orbit of the pinned base, `permutes` gives a permutation for each integral torus element $g$. Lift its torus coordinates to a geometric adjoint lift. After extension to the separable closure, [the class permutation](LieClassConjugation.md) multiplies the factor by the character of this lift. The integral character formula identifies this value with the multiplier of $g$. The formula for the extended conjugation, descent of rational conjugacy and [compatibility of the differential](DiagramLieAmbient.md) give the orbit relation in the ambient Lie algebra.

For a [pinned alignment](PinnedCoverTransfer.md), `LiftsAt` asks that every rational vector of the stable orbit lift to the projected class of one twist. `representatives` proves the common points form a system of representatives. Membership comes from the matched transporters. The lifting hypothesis gives coverage, and the refinement of the simply connected orbits gives separation.

`detecting_permutation` chooses $g$ with multiplier different from one and applies `permutes` to these points. In `coefficient` each common index is taken back to the refined representative of the specified twist, including the refining transporter's character. The pointwise comparison gives this coefficient as the Lie factor times the twist scalar. Hence `coefficient_permutation` proves that the same permutation multiplies the group coefficients of **all** twists by the same nontrivial number.

## Weighted cancellation

`PreservesTerms` requires [transport of weighted terms](LieTermTransport.md) on each face for pairs related by the ambient integral action up to the rational image of the covering Levi. This includes preservation of the lattice and quotient measure and a common translation of the weight vertices. Under this hypothesis `vanishes` uses `TermTransport.term_eq` for each pair in the permutation. Reindexing the finite sum on a face multiplies it by the nonidentity character value, forcing the sum to vanish. The regular comparison and integral expansion then give vanishing of the transferred sum without any normalization condition on the twist scalars.

The integral chart, face, first roots, barred inertia, lifting and transport of weighted terms are hypotheses of these applications.
