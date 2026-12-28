# Exact interpolation of finite local distributions

For a nonsquare \(d\) over a number field, `LocalRow d W` consists of
tuples of local norm-one points at a prescribed finite set of finite
places whose coordinates belong to \(W\). These may be singular points.
`localize` maps a regular global point satisfying the same restriction
to its local tuple. For a family of functions \(F_y\) on `LocalRow`,
`sample F` is its restriction along `localize`. The hypothesis
`LocalContinuous F` uses the topology induced by the coordinates on
the tuples. It requires no extension of \(F_y\) off the norm-one locus.

For open \(W\), `sample_iff` identifies the distributions on the test
indices \(y\) interpolated by `sample F` with those interpolated by \(F\).
Here interpolation allows a different finite linear combination of
samples for each finite collection of tests, and the combination must
work simultaneously on that collection.

The proof begins with a one-point version. By `finitePart_neBot`, the
filter on global rows approaching a tuple \(w\) is nontrivial whenever
\(W\) contains a neighborhood of its coordinates. `interpolate_limit`
applies `Interpolates.of_tendsto` to the single samples with weight one.
The passage from limits to exact equalities uses closedness of a linear
subspace in finite dimension. `interpolate_coordinates` only assumes
continuity of ambient coordinate functions at this one tuple.
`interpolate_local` uses `tendsto_sample` for functions on local rows.

By `Interpolates.iff_relations`, it now suffices to compare finite
relations between the functions. A relation on all local rows holds
on each global sample by restriction. Conversely, interpolation at each
local row carries every relation on global samples to that row. This
proves `sample_iff`. Consequently finite weighted sums of evaluations
and integrable weighted averages over a parameter space admit exact
interpolation. For averages, `interpolate_local_integral` moves each
finite relation inside the integral and uses its pointwise vanishing.

Finally `local_products_iff` applies `interpolation_iff` to products
with tests at a nonempty finite set of real elliptic places. For
distinct real tuples it suffices and is necessary that the coefficient
distribution of each real evaluation admit interpolation on the local
finite rows. The resulting samples use one global point for all places.
