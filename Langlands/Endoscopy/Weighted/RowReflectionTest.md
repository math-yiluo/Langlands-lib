# Reflection tests for placed rows

The normalization comparison in Mœglin–Waldspurger I.6.3 (13) motivates the comparison of torus terms. This module uses the reflection method developed in `ReflectionWordBlocks` and `SignedReflectionComparison` to treat the two signed inputs of `DiagramWordTransport`.

`ReferenceCup` takes the original period evaluations and their scalar duality, surjectivity of the original and scalar exponentials, unrestricted reference regularity, and square roots on the geometric tori and dual point torus. `Direction` identifies a row carrying a first-centralizer root, chooses a chamber, and provides the two pairs of normalizer words there. `Blocks` calls for data only in the cases allowed by the two root values on that row. The matrix and evaluation hypotheses are part of the input.

`Direction.test` uses invariance of the numerical rows and the scalar action to transport the arguments. `GeometricWords.reflectionCase` splits the proof according to the actual point values.

* At $(1,1)$, `PointData` gives the two rank-one parameter comparisons. `PointBlock.point` gives the two shifted norms, so the ordinary test applies.
* At $(1,-1)$, `PeriodData` gives the positive geometric block, the negative dual block, the action on its logarithms and the evaluation of its first-coroot periods. The signed geometric coroot applies the exponent of the row. `coefficient_sq` therefore gives the square equation needed for the positive shift. The dual side has corner value with auxiliary sign minus one. `ChamberPair.period` applies.
* At $(-1,1)$, `CubeData` gives the negative geometric block, a positive dual block with a specified square root of two, compatible logarithmic blocks, and simple-coroot evaluations on the original complex. The dual argument at one is one. The dual shift and the geometric corner value give `ChamberPair.cube`.

`ReferenceCup.signed` constructs the signed model for a trace map and compatible coefficient action, given such directions and blocks at each simple reflection. The reflection tests are proved in this construction. `ReferenceCup.relative` then applies the pinning reduction to identify the relative constant with the inverse reference value. It retains the root expansions, adapted data, logarithm and pairing compatibility, sign, continuity and asymmetric character hypotheses of that reduction. Constructing these inputs in a particular group and computing the reference value are separate questions.
