# Recovering the central class from a matrix cocycle

`matrixCentre` proves `MatrixCentreStatement` for every matrix chart.

First, `centerCriterion` detects membership in the scheme center on complex
points. If a point commutes with every complex point, its inner automorphism
agrees there with the identity. Smoothness gives reducedness. Since the group
is of finite type over an algebraically closed field and separated,
`hom_ext_rationalPoints` gives equality of the morphisms. Pulling back to any
test object gives the required commutation. The converse follows by taking
the identity pullback. Now `Ngo.dualCentre_map` identifies the coroot
annihilator with the scheme center. Faithfulness of the representation transfers
commutation in both directions and `MatrixChart.dual_eq` identifies its image
with the matrix kernel.

For the topology, `continuous_split_iff` tests continuity of a map to a split
torus on all rational characters. One direction is continuity of character
evaluation. In the other direction, choose a splitting. Each regular function
is a continuous function of the resulting character coordinates by
`exists_continuous_of_splitCharacters`. The regular functions induce the
rational point topology. On the pinned dual torus `eval_char` computes the
character indexed by a cocharacter $y$ of the original group as evaluation at
$y$. The character equivalence exhausts the rational characters. The torus
inclusion followed by the matrix representation is a closed immersion, hence
a topological embedding on complex points by `isClosedEmbedding_rationalMatrix`.
This gives the continuity equivalence even for functions with values in the
full center.

Finally `dualPointAction_section` computes conjugation by the Weil section.
Any other lift differs by a dual element, which commutes with the transformed
central element. These identities give `MatrixChart.centreCoordinates`.
Applying `CentreCoordinates.cocycle_iff` and `CentreCoordinates.cohomologous_iff`
then gives both assertions about cocycles.
