# Cuspidal summand realizations on the canonical general linear quotient

`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearCanonicalCuspidalSummandRealization`
proves `GeneralLinearCanonicalCuspidalSummandRealizationStatement` by specializing the published
`generalLinearCuspidalSummandRealization` to the chosen canonical split component.

The `L²` isometry from the positive quotient to the canonical quotient agrees with the right
actions. Its restriction to the positive-quotient cuspidal subspace has range the canonical
cuspidal subspace. This restriction is a closed embedding because the source is complete.
The inverse image of the input summand is closed and invariant, and its image equals the input
summand. A closed invariant subspace of the inverse image has closed invariant image, so
irreducibility of the input summand gives the required minimality on the positive quotient.

The published realization theorem gives the cusp-form realization and a linear class map on
the positive quotient. Injectivity follows from full support of the quotient measure and
faithfulness of the realization in continuous functions. Composing the map with the isometry
identifies the classes for the canonical measure. A closed embedding commutes with closure
of the range, which gives the stated equality with the input summand.

For the local equation, `generalLinear_formClass_finiteRepresentation` compares the actual
finite adelic action on the forms with right translation on the classes. The identity
`GeneralLinearGroupPoints.adelicHomeomorph_ofPlace` identifies the two finite-place insertions
under matrix coordinates. Right-equivariance of `canonicalL2Equiv` then gives the local
comparison for every finite-place matrix.

The existence and density implement Getz–Hahn, *An Introduction to Automorphic Representations*,
Theorem 9.7.3, pp. 265–266 (PDF pp. 277–278). The canonical quotient uses (2.20), p. 68 (PDF p. 85).
The retained source is `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
