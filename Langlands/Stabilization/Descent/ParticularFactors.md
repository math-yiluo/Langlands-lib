# Absolute components of the particular host

`ParticularFactorsStatement` expresses the factor decomposition of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, pp. 379–382, in the absolute root indices of the frame
of vol. 2, VII.1.1, p. 749. It is a derived statement about a compatible
pinning and an alignment with a based geometric root datum.

For a root of the frame, `Alignment.label` reads its absolute root
index, transports that index back through the alignment, and uses the
pinning to obtain an embedding and a root of the split group. Despite
the name `OrbitRoot`, the frame still distinguishes individual absolute
roots. Their pairing uses the image of the lifted coroot in the frame
torus.

`Alignment.Factors` asserts that the simple roots, pairings and twist
are precisely those of the corresponding factors. Two absolute roots
have the same embedding exactly when they can be joined by a chain of
nonzero pairings. This describes all absolute roots, including those
outside the chosen base. The reason for connectedness within a factor
is that each of the listed diagrams is irreducible.

The last assertion deals with the Weyl correction. Suppose conjugation
by `n` carries the full torus to itself as in `Carries`, and the
character of the permuted root at the conjugated point is the character
of the ordinary Galois translate at the original point. Then the new
embedding is the old one postcomposed with the field automorphism.
Indeed, inner conjugation in the geometric product acts separately in
each factor. A Weyl correction can change the root within one factor,
so the conclusion of `action` specifies only the embedding. This module
states the comparison without proving it.
