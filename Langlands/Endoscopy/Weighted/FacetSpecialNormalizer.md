# Specialness for a prescribed maximal split torus

The definition `Chart.Special` uses one maximal split torus in the chart.
`exists_mem_reflectionGroup_of_special` transfers its conclusion to every
maximal split torus with the same geometric containment condition. For any
normalizer element of the latter torus, it supplies a normalizer element in
`Chart.reflectionGroup` with the same action on characters.

Both torus maps factor over a separable closure through `Chart.torusIncl`.
Their images commute on generalized points after base change. Faithfulness
of pullback gives commutation over the base field. Maximality then gives a
factorization in each direction by `IsMaximalSplitTorus.exists_factor_of_commute`,
so the two images on rational points agree.

Over the infinite ground field, `normalizerPointsInfiniteField` identifies
the scheme normalizer and centralizer on rational points with those of the
rational image. Thus specialness applies to the given normalizer element
and yields an element in the reflection subgroup inducing the same
conjugation on the common image. Their ratio lies in the centralizer,
which acts trivially on the character lattice.

The auxiliary result `reflection_action_sq` applies the reflection formula
twice. The pairing of a root with its coroot is two, so the first reflection
negates the character's pairing with that coroot and the second restores
the character.
