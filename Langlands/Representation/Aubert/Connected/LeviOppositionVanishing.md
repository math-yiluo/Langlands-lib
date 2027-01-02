# Vanishing of natural opposition arrows

`Connected.LeviOppositionVanishingStatement` asserts that for every proper
size $t$ and every `LeviOpposition` on the product of full-rank Levi
categories, a natural transformation $\mathrm{Id} \to W$ is zero. The
quantifier includes finite-length objects with self-extensions. The
statement makes no vanishing claim about the space of maps $Y \to WY$
at an individual object.

This is the naturality hypothesis of
`Langlands.CategoryTheory.RankOneBoundaryStatement` specialized to the
Levi family. At a moved index, the coordinate idempotents distinguish the
source and target. At a fixed index the intended input is
`Langlands.SmoothRep.CentralPullbackVanishingStatement` with the central
separation in `RationalOppositionSeparationStatement`. For the coordinate
convention of `LeviOpposition.view`, the conjugating automorphism used in
that separation is the inverse of `LeviOpposition.e`.
