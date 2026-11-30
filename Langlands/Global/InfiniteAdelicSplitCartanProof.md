# A maximal torus gives a split Cartan subalgebra at infinity

`infiniteAdelicSplitCartan` proves `InfiniteAdelicSplitCartanStatement`.
The proof applies `infiniteAdelicSplitCartan_of_placeRanges` to the
differentials of the base changes of the maximal torus at the complexified
infinite places.

The base change to the lifted complex field is connected reductive and
the base-changed torus remains maximal. The field is algebraically closed
and its complex algebra map is an isomorphism. The torus differential
therefore has split Cartan range by `Lie.isSplitCartan_complexTorusRange`.
That theorem uses the adjoint weight decomposition, the root lines and
the normalized opposite root brackets for a split maximal torus.

The assembly takes the product of the complex-place Cartan subalgebras
and transports it across the Lie equivalence from the complexified
archimedean tangent Lie algebra. The torus range comparison identifies
its carrier with the complex span of the prescribed curve tangents.
The complexified tangent of a central cocharacter of the Levi yields the
parabolic element. Its integral eigenspaces identify the zero and
strictly positive parts with the prescribed Levi and radical spans.
