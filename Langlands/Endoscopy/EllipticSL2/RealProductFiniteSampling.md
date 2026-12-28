# Regular global points near arbitrary finite norm-one tuples

Let \(K\) be a number field and \(d\) a nonsquare in \(K\). At a finite
set of finite places choose any local norm-one points \(w_v\) in the
quadratic algebras defined by \(d\). Write `localCoords w` for the tuple
of their real and imaginary coordinates in the basis \(1,\sqrt d\).
Some algebras may split and some imaginary coordinates may be zero.

`exists_global_atFinite` finds a global norm-one point with nonzero
imaginary part in any prescribed neighborhood of this tuple. It does
not require real places. `finitePart_neBot` says more explicitly that
global regular points restricted to any such neighborhood approach
the tuple in the sense of the filter pulled back along `finitePart`.
For a nonempty finite selection of distinct real places where \(d\)
is nonsquare, `dense_globalSamples_of_local` also allows the real
components to approximate any real norm-one tuple.

These consequences of weak approximation use two elementary reductions.
`Cayley.exists_regular_coords` keeps a regular point fixed. At a central
point it multiplies the point by `Cayley.point` with parameter approaching
zero through nonzero values. The denominator tends to one and the
imaginary coordinate stays nonzero since the original real coordinate
is nonzero. The proof uses only coordinates, so it works in the split case.
`regular_finite_nhds` applies this construction in a product neighborhood
inside the prescribed set.

For the finite assertion, `finite_nhds` pulls the resulting neighborhood
back to the parameters. `denseRange_numberFieldFiniteCompletionDiagonal`
approximates them by one global parameter. An extra open condition at
infinity excludes the zero parameter even when the finite set is empty.
`Cayley.im_point` and `atFinite_point` then give the required point.
For the assertion with real components the same neighborhood reduction
allows a direct application of `dense_globalSamples`.
