# A moved label in a column of the induction operator

`InitialMovementStatement` is a derived step toward the sign at a missing
length-one class in AGIKMS, Lemma 7.2.2(2), p. 123. It combines the two
rank-one computations `InitialRationalExchangeStatement` and
`InitialComponentExchangeStatement` on the packet table. It uses the
actual assignment of dual labels through `JacquetHead.Action`.

Let $I$ be induction at exponent zero on the free commutative monoid of
irreducible labels of the table. Start with a discrete occurrence $t$ whose
parameter has no block on the chosen line $b$. `InitialMovement` says that
if $I[t]$ is nonzero then some label of positive multiplicity in $I[t]$ is
moved by the given permutation. Here the permutation is $U^{-1}$, the
one carrying tempered labels to their assigned duals.

Besides `InitialSupported`, assume `InitialColumn.Realized` on these
nonzero columns. This requires support at a single group $H$. The map
`classes` sums a chosen class of each label over that group, weighted
by multiplicity. The calculation required at $H$ depends on its kind.

* For a connected group the class after pullback to the rational point
  group must be that of normalized induction from an irreducible cuspidal
  representation of a maximal standard Levi (`Cuspidal`).
* For a full even orthogonal group there must be a label $\pi$ in the column
  with one of the following computations. In `Signed` the first differential
  is injective, the signed terms of degrees zero and one have classes
  $[\pi]$ and the class of the column, and the assigned model is realized
  by the signed terminal quotient in degree one. Alternatively the plane
  criterion `InitialComponent.Plane` applies to $\pi$ with a distinct
  extension. The set of root indices in the signed case is supplied for
  each group, with the finite ordering used by the complex.

The statement does not assume the names of the two summands of the
column or the value of the dual of either. It leaves the realization of
induction and the packet and Jacquet conditions in `InitialSupported` as
explicit hypotheses.
