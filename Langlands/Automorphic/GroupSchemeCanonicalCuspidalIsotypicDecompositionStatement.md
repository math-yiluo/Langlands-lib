# Isotypic decomposition on the canonical cuspidal Hilbert space

`GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement` formulates
the Hilbert-space conclusion of Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Corollary 9.1.3 and (9.5), printed p. 241
(PDF p. 253), on the canonical quotient \([G]=A_GG(F)\backslash G(\mathbb A_F)\).
The statement uses a connected reductive group over a number field and
the parabolic input of `canonicalFullAEL2CuspidalSubmodule`. This
submodule consists of the canonical square-integrable classes with
almost-everywhere vanishing proper parabolic periods. Its Hilbert
structure comes from the canonical quotient measure.

The action is right translation by \(G(\mathbb A_F)\). The positive
split centre acts trivially on this quotient, so the action has the
same invariant subspaces and intertwiners as the action of
\(A_G\backslash G(\mathbb A_F)\) used in the book.
`canonicalFullAEL2CuspidalBoundedRightAction` specializes the bounded
restriction-quotient action to the canonical split components. Its
application agrees with the action of
`canonicalFullAEL2CuspidalSubrepresentation`.

The analytic premise is compactness of the integrated right action
for every compactly supported continuous weight on \(G(\mathbb A_F)\),
on the positive-torus model for the supplied finite split-torus
presentation of the canonical component. This uses the Library's
adelic Haar measure and the same compactness premise as
`GroupSchemeFullAEL2CuspidalDecompositionStatement`. Getz–Hahn deduce
discreteness using a compact integrated Dirac sequence in Lemma 9.3.1
and Corollary 9.3.2, printed p. 247 (PDF p. 259). Here the isometry
between the positive-torus and canonical cuspidal spaces identifies
the integrated actions, so compactness supplies the input to the
general discrete decomposition on the canonical space.

The conclusion gives an internal Hilbert sum of closed irreducible
invariant subspaces of the canonical space.
`UnitaryIsotypicHilbertSum` groups these summands by equivariant
linear isometric equivalence. Each fibre is finite, each grouped
projection is the sum of the projections in its fibre, and each
component is the supremum of all closed irreducible invariant
subspaces of its class. This includes the finite-sum part of the
argument for (9.40), printed p. 266 (PDF p. 278).

Literature ID `getz-hahn-2024-automorphic-representations`.
Retained PDF SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
