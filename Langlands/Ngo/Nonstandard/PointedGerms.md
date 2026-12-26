# Specialization on pointed charts from polarized cap pairings

Fix generic points of the supports meeting an open on the pointed chart.
For a strict inclusion indexed by $i<t$, the comparison concerns the
summand with support $t$. It runs from ordinary degree $-z_t$ at its generic
point $x_t$ to the rows at $x_i$. This is the use of the specialization
argument of Ngô, Proposition 7.7.4, in `PointedCapTransport`.

Two conditions separate the weight and local inputs.

* `HasWeightedAffineModel` asks for a finite-field model as in
  `HasAffineCapComparison`, with affine weight at most $-2$ and successive
  columns pure of weights $w+n$. Its `kills` lemma applies the geometric
  vanishing theorem to this model.
* `HasLocalTateCaps` uses coordinates on the full Tate fibres of a common
  coefficient module at both points. The local specialization, its fixed
  split image on the abelian quotients and the comparison with the residue
  Galois action are hypotheses. The map between the two abelian spaces
  lifts along the special quotient, specializes on the full spaces and
  projects along the generic quotient. `HasIntermediateCaps` is required
  for this map and the restricted generic row representation.

`PointedCapTransport.of_germs` fixes polarized quotients, linear cap
operators computed on germs and lifts of generators realizing the ambient
exterior actions. The inclusion of the retract must respect those actions.
Given perverse coordinates and compatible actions on the support blocks,
apply the weight test to the larger support in each strict pair. Unpack
the local data and apply `IsSupportSummand.diagonal_specialization` to
that support at $x_t$. This gives the required family of row comparisons.
The weight test uses the coordinates at $x_t$ alone. The local hypothesis
may use the common perverse splitting, row actions and lowering properties
at all the points.

The construction of the geometric models, the lift and germ comparisons,
and the strict local data are separate from this implication.
