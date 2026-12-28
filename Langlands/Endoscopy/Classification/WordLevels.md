# Character levels and residual paths in the word calculation

This is a refinement of the [ordered Levi reduction](WordOrdered.md) in the setting of [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Remark 1.6.2, §1.10 and §7.6(c). It combines finite tests on the whole packet with a separate induction for partners at the proper residual keys.

`LevelTests` keeps the supported operator and ordered comparisons, the principal comparison, the empty geometry, and the unit and residual extension at length zero. At each positive-length presentation it takes [marked coordinates](WordCosets.md) and a chart. The chart predicate is a parameter. Its use in `level_reflectionTests` requires an implication to `OrderedChart` for positive-length presentations through the degree bound.

For full even orthogonal groups there are three more inputs.

* One [character level](CharacterLevels.md) satisfies the finite orthogonality equations on the target packet.
* When no positive-length presentation exists, second countability is assumed. In the other case `LevelTests.second` extracts it from marked coordinates.
* From the residual key of each positive-length presentation there is a [residual path](ResidualPath.md) with the same chart predicate. The path terminates at degree zero or at a finite character calculation.

`LevelTests.generators` uses the identity extension to obtain the action laws on the whole presentation. The supported comparisons supply traces on the kernel, hence descent and the whole model. The finite equations then give the whole generator tests without a target intertwining relation.

`level_reflectionTests` uses the conditional ordered comparison on classes along the chosen paths. Because the kind of group is preserved, a determinant action is needed only when the target is full even orthogonal. The action at each proper residual key gives the signed Levi data there and the pairs needed for the positive presentations. The marked coordinates give normalization.

`wordAt_of_levels` specializes this to a non-tempered parameter over a local field. It extracts the dual dimension identity from the tower strings and the lower operator properties from smaller word packets. Given `PureRange`, reflections, the ordered statement and its lemmas, the indicated charts and the level tests, the reflection argument yields `WordAt`. The geometric comparisons and finite equations are hypotheses.
