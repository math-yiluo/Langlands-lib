# The proper tempered step with general Whittaker spaces

`CommonStageStatement` applies at a proper presentation $q$ of a tempered
parameter of the given `LocalSystem`. Assume `Below` at the ambient group,
its restricted comparison, the data `Presentations` and `InductionInput`,
and the following condition for each word with trivial permutation. Some
residual group automorphism makes `TablePlace.CommonRows` hold at that
word, with the given restricted comparison.

`CommonRows` uses residual pairedness, multiplicity freeness and the
second endoscopic relation for strictly smaller tempered keys at the
residual group. As in `SignedRows`, it requires signed inducing data and
one of the following comparisons.

* For the ordinary comparison it requires an admissible selected source,
a selected target, the source geometry, matching test data and finite
rows. The action calculation can use `Ordinary` or the equations of
`CommonCell` on the full inducing Whittaker space.
* For the exterior comparison it requires the exterior rows for the
restricted comparison and either `Exterior` or `ExteriorCell`. The latter
allows a total residual Whittaker dimension of two without requiring
one dimension at each nonzero occurrence.

The conclusion gives `Relations`, multiplicity freeness and temperedness
of the packet members at the parameter, and `Realizes` at $q$ for the
prescribed occurrence counts. This is a conditional reduction of the
proper tempered step. The geometric and analytic inputs remain hypotheses.

The motivation is the distinction between ordinary and even orthogonal
local intertwining relations in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §§1.5–1.6, 1.10, Theorem D.2.1
and Remark D.2.2. The formulation by words and alternative Whittaker
calculations is internal to this reduction.
