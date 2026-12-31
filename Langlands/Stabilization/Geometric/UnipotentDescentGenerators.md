# Generators for comparison by normalized descent

Arthur, *A stable trace formula I*, §10, pp. 139–140, compares transfer
and restriction using regular orbital integrals. This module gives a
linear reduction for applying that comparison to the two tests in a
common presentation. It uses the finite blocks of `PlaceTests` with a
single joint archimedean factor.

`HaarFamily.descentSpan` is the sum of the stably null space and the
span of differences of height restrictions with a `CommonDescent` on
each pair of represented components of one regular class. The components
are paired by a permutation, which can depend on the two tests. A change
of either test by a stably null test preserves membership of the difference.
`descentSpan_le` uses the Haar normalization on regular lifts to convert
these descents to the pairings defining `comparisonSpan`.

For a function $d$ from an input space to the common space,
`DistributionBasis.ByDescent` requires that for each regular class in a
specified set the inputs whose images lie in its descent span generate
the input space. It also requires weighted approximation for the other
regular classes. `of_tensors` proves the spanning condition by induction
on the tensor product when a surjective linear map sends every pure
tensor to such an input.

In `of_transfer` the function has the form $d(f)=l(Lf)-r(f)$, where $L$
is a fixed linear transfer and $l$ sends stably null tests to stably null
tests. Choose a match on each block using local transfer. The difference
between $Lf$ and the target of the pure matching tensor is stably null
by `linear_match_pure`. Applying $l$ and adding this error to the given
comparison of the pure pair proves the condition for `of_tensors`.
Surjectivity of the source map is an input.

`Common.null_of_descent` uses `null_of_comparisons` on the pullbacks of
two linear test families. Their difference is linear, so spanning can be
applied separately at each regular class before passing to the remaining
classes by approximation. The normalized descent data for the generators
and the approximation hypotheses are external to this reduction.
