# From rectangular tests to arbitrary lattice cosets

`tensorCosets` proves `TensorCosetsStatement`. The two conclusions use
rectangles in different ways. `CosetVolumes` allows us to choose the target
cosets, while `CosetIntegrals` must hold for **any** finite family of them.

## Volume columns

For a pair of factor cosets $u,v$, take the coset of the product subgroup
with the pair of centers. Membership is coordinatewise, so `test_rect`
identifies its indicator with the tensor of the two factor indicators.
By the hypothesis on the row distributions and `Distribution.tensor_apply_tensor`,
its value in row $T_i$ is $A_i.\mathrm{volume}(u) B_i.\mathrm{volume}(v)$.
For each source coset, use the rectangles from the given list of pairs.
This keeps the list fixed as the finite set of rows varies and retains the
coefficients supplied for each such set.

## Character integrals

On each factor, a Schwartz–Bruhat test is invariant under translation by
some compact open subgroup. `latticeCosetSpan` puts the test in the span
of that subgroup's coset indicators. Now `exists_eq_sum_tensor` decomposes
a product test into a finite sum of tensors. Applying span induction to
both factors and using bilinearity puts it in the span of rectangular
indicators. The lemma `spans` extracts a finite set of pairs witnessing
this membership, even for the indicator of a nonsplit coset.

For the requested finite set of target cosets, take the union of these
finite sets of pairs. Apply the hypothesis once, with this union and the
original finite set of source cosets. It supplies the source equations
with the scalar $\gamma$ and gives coefficients $c_j$ on a finite row set $S$.
Compare the two linear functionals on product tests

\[
  \phi \longmapsto T_i[\widehat\phi], \qquad
  \phi \longmapsto \sum_{j\in S} c_j T_j[\phi].
\]

For the specified product measure, `bicharacterFourier_prodBilinForm`
factors the transform of a tensor for the orthogonal sum pairing.
By `fourierLatticeCoset`, a row evaluated on a transformed indicator is
its `gauss` entry. Thus the equations on pairs give equality of the two
functionals on every rectangular indicator in the union. Span induction
extends the equality to each requested indicator. Evaluating both sides
there gives the target equations with the same coefficients as on the source.
