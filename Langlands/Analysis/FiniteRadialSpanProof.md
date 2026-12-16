# Proof of uniform bounds from a finite-dimensional radial span

`finiteRadialSpan` chooses finite coordinates on the span of the radial functions. For each index, the coordinates of the generator at a group element vary continuously with that element. Indeed the map to the space of functions is continuous coordinatewise, and the coordinate isomorphism on the finite-dimensional span is continuous. Evaluation at `r x` becomes a continuous linear functional on the finite coordinate space.

A nonzero linear functional has nonzero value on some generator, since vanishing on all generators implies vanishing on the span by induction. Fix a point `k` in the compact set of parameters. If the chosen generator is at `y`, use right translation by `k⁻¹ * y`. Evaluation on the translated generator gives a continuous family of functionals on the dual space that detects the chosen direction at `k`. On the evaluations at `r x` this family has the assumed bound for the corresponding right translate.

Apply `radialMajorant` to the evaluation functionals. The resulting continuous square-integrable function bounds one plus their norms. For any given index, the generator coordinate norms are bounded on each compact set. The operator norm inequality gives the asserted estimate with the same majorant for every index and compact set.
