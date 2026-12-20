# Computing compact volumes from labels

`labelledTorusIndex` proves `LabelledTorusIndexStatement`. The key
step is to show that the residue characters defined by a toral label
are exactly those counted by `TorusIndex.index_eq_card`.

## Passing between actions

The two descriptions agree on multiplicativity and the existence
of an exponent prime to the residue characteristic. For equivariance,
`index_at_label` passes between the actions as follows.

* Restrict an absolute Galois element to the tame field and take
  the corresponding tame operator. `labelLatticeAction` gives a
  Levi Weyl correction fixing the label and identifies its corrected
  lattice action with that of the original Galois element.
  `TameFrame.realizes_iff` identifies the two residue actions.
  Thus the label condition implies absolute Galois equivariance.
* Conversely, realize any tame operator on the tame field, then
  extend that automorphism to the separable closure by surjectivity
  of restriction to a normal subextension. For every correction
  fixing the label, the same action identities transfer absolute
  Galois equivariance back to the label condition.

The resulting count equals the index. `reductionHaar` gives positivity
and expresses the compact volume as the index times the positive
subgroup mass, which `labelLatticeAction` identifies with the label
mass. To use the chosen representative of a label orbit, transport
the point by an inverse Levi Weyl element and precompose the chart
by the original element. `ToralChart.align` applies for an invariant
Levi, and the new chart computes the same subgroup index.

## Two regular charts

The corollary `regularChartCompact` uses `regularChartComparison`
with `tameOperatorStatement`, `tameEquivariance` and `toralAlgorithm`
on both sides. Its Levi Weyl correction makes the two lattice actions
equal on related Galois elements. The two projections of the relation
are surjective, so `torusIndex` applies to the corrected charts.
The two original charts already have the same positive mass from
their common label orbit. The compact volume formula of
`reductionHaar` therefore gives equal volumes for the two given
reduction Haar measures.
