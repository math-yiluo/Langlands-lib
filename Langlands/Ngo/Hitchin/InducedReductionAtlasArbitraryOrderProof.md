# Lifted Picard charts for the norm and differences

The theorem `inducedReductionAtlasArbitraryOrder` gives a `ReductionAtlas`
for each of `A.norm` and `A.diff` in the supplied neutral presentation `A`.
It applies `inducedReductionAtlasArbitraryOrderReduction` with the following
inputs.

* For the norm, the source group \(K\) has power coordinates `D` indexed
  by \(I\) over the restriction of units \(J\). For differences, the source
  group \(W\) has coordinates `D.comp Q` indexed by \(I \times G\) over
  \(J\). Thus `unitPowerBunAtlas` supplies both source presentations, with
  index universes `w` and `max w v` respectively.
* `inducedNeutralLifts` provides the geometric lifts of target torsors
  along the two specified maps over every algebraically closed extension
  in the statement.
* `extensionPresentation` shows that extending the source family along
  each smooth surjection gives a smooth surjective presentation of the
  target bundle stack. The reduction uses the corresponding geometric
  lifts here, having established affineness of the neutral targets from
  the connected fibres on the given open and the neutral inclusions.

In each case the chart stays locally of finite type over the field.
`ReductionAtlas.ofPresentation` retains both families and the equivariant
map between them, with the target family giving the chart on torsor
classes. These arguments impose no restriction on the characteristic
relative to the order of \(G\).
