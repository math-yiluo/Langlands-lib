# The two covering formulas at a fixed row

`DescentEndpointCoveringStatement` separates the covering calculations
of MW VII.5.8 (4) and VII.5.9, pp. 830–832, from the use of VI.5.6 to
compare the two coefficient values. Fix the pair, the parent test `f`,
the occurrence `h`, the triple `t` above it and **the given row** `r`.
Use the same universe for the coefficient systems downstairs and on
the simply connected covers, as in `CoveringSpecialization`.

The conclusion consists of `DescentCorrection.Covering` on `t.val` and
the existence of `P : DescentIndividual.Product B.Y h r` satisfying
`P.Laws` with indices `fun x => B.rows h x t`. Thus for a triple `z`
in the complement in `DescentSeparation.Diagram.Compared` one can take
`h := B.π z`, `t := ⟨z, rfl⟩`, and the specified remainder row. This
leaves both of its tests fixed. There is no cost bound, inner
hypothesis or assertion that the two evaluations agree.

`FirstTensor` asks for the local nilpotent identifications and a tensor
realizing the first coefficient. These follow by projection from
`r.model.D.Correspond r.model.C r.model.E`. Alternatively,
`NonstandardComparisonStatement` gives both existences from the local
and germ fields of the presentation and finite slices for every
multilinear form representing the first chart. The support calculation
uses only this part of the comparison. Indeed `U.Products` and
`U.Decomposes` give the expansion of a test with vanishing stable germ,
using `CoveringChartStatement` and nonemptiness of the places from the
identity marking in the specialization. The first part of
`CoveringGermStatement` annihilates the resulting zero rows against the
first tensor. The exponential remainder vanishes by the source germ
condition. This gives support of `CoveringGerm.form r` and its evaluation
on ordinary tests, as in `CoveringGermProof`.

For the second chart, `Central` keeps the transfer of `f`, the child
component data and the common covolume. The hypotheses on diagrams,
descent germs and principal support give support on the child.
`CoveringCentralizerStatement` then gives the required second evaluation.
On the first chart, `CoveringSpecializationStatement` identifies the
pullback using the specified model on `{ A with D := CoveringGerm.form r }`.
`ExpansionData` distinguishes two ways to finish the product calculation.

* With branch terms, use the same pullback `A.pull = N.pull`, the
  normalization at `B.rows`, the two germ expansions in `N.Realizes`
  and the local orbital identity `N.factors.Orbital`. These are the
  hypotheses for the product calculation in `CoveringBranches`.
* With no relevant profile, the first test must be zero in this
  alternative. Take an empty set of product terms. The first orbital
  equality is evaluation at zero and all assertions indexed by a
  profile or a product term are vacuous. The support, specialization
  and centralizer hypotheses are still required. This alternative
  permits use of the empty sum without choosing a distinguished local
  branch. It does not derive vanishing of a transfer from empty
  relevance, the separate step in VII.5.6, pp. 822–823.
