# The height-domain Jordan product

The orbital lifts of J. Arthur, *A stable trace formula I. General
expansions*, §1, pp. 17–19, are taken in the central height domain.
For the local product underlying *A stable trace formula II. Global
descent formulas*, §1, (1.8), one needs to multiply the semisimple lift
by a point from the descendant. Here both height domains are the full
products of local points.

## Vanishing of heights

Suppose every rational central cocharacter of a connected reductive
group vanishes. The [rank-zero split component](../TrivialSplitComponent.md)
then detects all rational characters by the injectivity in
`Langlands.GroupScheme.characterRestriction`. All homomorphisms out of
the trivial torus agree, so `HasTrivialSplitCenter.characters` gives a
trivial character group. Its additive maps to the reals all vanish.
Thus `domain_eq_top_of_trivial_split_center` proves that every local tuple
has height in the required image whenever every global component has
this property. The proof passes through the component chosen in the
definition of the [domain](../../HeightDomain.md).

## Application to the quarter turn

Use [ModelOrbit](ModelOrbit.md) with the same hypotheses on the two
global groups. For $SL_2\times SL_2$ semisimplicity gives the vanishing
of central cocharacters. For the model it follows from
`CentralizerStatement`. The resulting equalities `ambientDomain` and
`modelDomain` apply for any finite $S$. `heightInclusion` restricts the
local inclusion to the height domains and remains injective.

`rotationLift` is the tuple of the rational quarter turn in the first
factor with identity in the second. The identity extension acts as the
identity on tuples by `TrivialQuotient.pointsAt`. Under `JordanStatement`,
`rotationLift_semisimple` obtains semisimplicity at each place from the
localized Jordan decomposition. For $S$ containing the essential places,
`height_jordan` multiplies this lift by the image of the shear lift.
After forgetting domain membership proofs, `modelOrbit_x` and
`modelDescendant_jordan` give precisely the lift of the rational pair.
