# Spherical Whittaker rank one in small degree from the dyadic upper bound

`KPThetaSphericalWhittakerRankOneKFiniteOfDyadic` is the implication from
`KPQuadraticExceptionalWhittakerUpperBoundStatement` to
`KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement` in the same
universe. It applies to covers of degree one or two over number fields,
including those with real places. The conclusion concerns the compact-finite
sections in the small-degree statement and assumes the given exceptional
residue limits and tame rank-one hypothesis.

This is a reduction of the factorization in Kazhdan and Patterson,
*Metaplectic forms*, §II.2, proof of Theorem II.2.5(b), p. 126.
The dyadic multiplicity bound for the double cover of GL₂ is an input.
The argument does not require the existence of exceptional residues for
arbitrary sections.

## Proof

The theorem `kpThetaSphericalWhittakerRankOneKFiniteOfDyadic` first applies
`kpExceptionalUniformBounds` to the canonical rational lift. The membership
criterion for the submodule of compact-finite sections identifies its underlying
set with the domain used in `translatedWhittakerLimit`. Applied with the given
additive character and evaluation point 1, this limit theorem gives continuity
and rational invariance of each residue. These two properties define a
submodule, so they hold throughout the span of the residues.

Package the additive character as a nontrivial unitary character. At each
selected finite place, `rank_kpWhittakerFunctionals_le_one_of_smallDegree`
uses the tame hypothesis and the dyadic bound to control the dimension of
the local Whittaker space. Now
`exists_dual_kpRealizationTensorSpace_of_local_bounds` gives a common linear
form on the tensor product. For each joint intertwiner, its image lies in the
residue span, so the continuity and invariance just proved apply to every image
vector. The factorization therefore holds for all the required evaluations,
with the same linear form for every intertwiner.
