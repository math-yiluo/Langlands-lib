# Recognizing the shear by matching tests

The ordinary distribution correspondence in Arthur, *A stable trace
formula II*, §1, pp. 11–14, can be tested on the one ambient orbital
coordinate in this example. As in [the germ calculation](ModelGerms.md),
use the quarter-turn slice and ordinary germ transport $R$. Assume
conjugation compatibility for the model unipotent coordinates and the
singular normalization at the ratio of the two chosen orbital measures.

`MatchesQuarterTurn` means that on every pair of matched tests the
ambient orbital coordinate of the quarter turn paired with the shear
agrees with the rational component average of a specified unipotent
coordinate. By `matchesQuarterTurn_iff` this holds precisely for the
model shear label. Indeed, normalization identifies the ambient form
with the transported shear. The transported form of any matching label
then agrees with that form on every ambient test, since every such test
has a matching descendant. Equality of transported forms puts the two
labels in one orbit. [Local connectedness](ModelLabels.md) makes that
orbit a singleton. Conversely transport of the shear has the required
agreement by the evaluation property of germ transport.

This argument needs no basis property for the entire ambient block.
`modelNormalizedOrbit_eq` uses the rational component order one and the
local singleton orbit to evaluate `normalizedRationalOrbit` at any
matching label as the given coefficient of the model shear. Thus
`quarterTurnFibre_apply` evaluates a sum weighted by the invariant
indicator whenever its term before weighting at the quarter turn is
this normalized orbit sum. The terms at the other indices drop out by
[arithmetic vanishing](RotationFibre.md).
