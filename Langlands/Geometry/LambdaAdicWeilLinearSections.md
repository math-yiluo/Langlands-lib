# Linear sections in the condensed model

`linearSections` uses the inverse of the equivalence from adic sheaves to
condensed modules, followed by adic global sections. The two natural
isomorphisms `linearSectionsLowerStarIso` and `linearSectionsForgetIso`
compare these sections with direct image and with abelian sheaf sections.
On the image of the equivalence, the second comparison is evaluation at the
terminal object of the pro-étale site. The compatibility
`linearSectionsForgetIso_lowerStar` uses the formula for restriction to that
object and the direct-image comparison of the two coefficient models.

Faithfulness of the forgetful functor transfers the restriction identity on
module sections to `linearSections_pointPullback`. On a separably closed point,
the scalar-preserving sections comparison gives `linearSectionsIsoPointSections`.
Exactness follows from exactness of point sections.

The constructions use the `weil-conjectures` adic and condensed coefficient
models and their scalar and direct-image comparisons. They implement the
linear sections step of Joint 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).
