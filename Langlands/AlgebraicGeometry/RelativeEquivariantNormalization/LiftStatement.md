# Lifting the relative action by comparison of classifying maps

`Langlands.AlgebraicGeometry.RelativeActionLiftStatement` isolates the lifting
step in the equalizer construction described in
`Langlands.AlgebraicGeometry.RelativeEquivariantNormalization`. It assumes
`NormalizationModuliStatement` and uses the same base, cover, group scheme
and action as `RelativeEquivariantNormalizationStatement`.

Let $N$ on $B$ be any universal ordinary family for $Y$. The assertion gives
a second cover $V$ of $X$ satisfying the same curve cover conditions, a
separated finite type fine normalization space $D$ for $V$, and two maps
$c,d:B\to D$ over $A$. The required properties are as follows.

* If an ordinary normalization $M$ over $S$ is classified by $t:S\to B$,
  with its cartesian identification, then $ct=dt$ exactly when $M$ admits
  a lift of the group action preserving its parameter.
* Every ordinary cartesian arrow between families with such actions respects
  the actions on all test schemes over $X$.

The comparison comes from taking $V=W\times_X Y$ and comparing the pullback
along projection with its transform by the action. The statement only
requires the existence of a cover and maps with these properties. This
lets the equalizer argument use ordinary geometric point bijectivity for
both covers without choosing coordinates on the group scheme. No restriction
on the test schemes is imposed.
