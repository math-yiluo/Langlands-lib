# Residual component and shift formulas

`OrderedChartShiftsStatement` compares the representative used in an ordered
residual row with the actual lift in a packet chart. Fix the operators $R$,
an index $G$ and a choice $I$ of index-two reflections.

* `ComponentCoordinates` requires `EmptyGeometry` at every key in range.
  For positive presentations at such a key whose residual index is full
  even orthogonal away from the split zero-dimensional endpoint it also
  requires `SliceChart`. This supplies ordinary parabolic coordinates with
  the component law of `ParabolicModel.Coordinates.Components`.
  Together these hypotheses imply
  `PreservesReflection` for the section in the given model and for every
  restriction of the packet assignment by standard degree. The section need
  only split the projection. Its image need not be the particular Levi
  subgroup of the ordinary coordinates.
* Independently, any packet charts `Y` satisfying `UsesReflections I Y`
  satisfy `WordShifts I Y`. For each action and each representative word $z$,
  put $n=\operatorname{word}(z)$ and $m=(1,\varepsilon(z.s₀))$, where
  $\varepsilon$ is `OrderedSwap.shift` on the residual key. The shift for
  $n$ is the image of $m$ under the Levi section. In `LiftData.raw` the
  normalized section values are acted on by the inducing representation at
  $m^{-1}$. In `LiftData.extension` the inducing representation acts at $m$
  before the original extension. These assertions hold for all classes in
  the residual support.

The first implication uses the identity projection in the empty case and
the radical and Levi clauses of the component law in the positive case.
The second uses the determinant on the quotient by the
central relations and the projection of the given Levi section. In
particular the two shifts use precisely the same representative on the
inducing space. The formulas are independent of any scalar action on packet
summands.
