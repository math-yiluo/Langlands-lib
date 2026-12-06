# The inclusion of a Harris summand in relative cohomology

Let \(S\) be a compact- and Lie-stable submodule of the compact-finite part of
a Harris representation. Assume the representation is unitary on the
multiplier norm-one subgroup and has a central character.
`harrisSummandProjection` constructs a retraction of the inclusion of \(S\)
that intertwines the compact and Lie algebra actions.

The construction uses orthogonal projection onto the Hilbert closure of
\(S\). The projection commutes with the multiplier-one action by the
unitarity and stability of this closure. On a compact element, or on a real
one-parameter subgroup, the central scalar normalization reduces the
commutation identity to the multiplier-one case. Commutation with the compact
action preserves compact-finite vectors. The compact-finite vectors in the
closure are precisely \(S\), so the projection takes values in \(S\).
Differentiating the commutation identity along real exponentials gives
equivariance for the real Lie action. Complex linearity gives equivariance
for its complexification.

Tensoring the inclusion and projection with the algebraic coefficient gives
split maps of cochain complexes. `harrisSummandCohomologyMap` is the map
induced by the inclusion, and `injective_harrisSummandCohomologyMap` proves
that it is injective in every degree. The ambient cohomology results then
give finite-dimensional summand cohomology for finite-dimensional algebraic
coefficients and vanishing in degrees greater than \(2(n-1)\).
