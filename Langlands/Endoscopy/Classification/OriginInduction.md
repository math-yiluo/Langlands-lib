# Proper packet unitarity from a single parabolic calculation

The induction order follows Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.6 and 1.10. `OriginInduction` is a sufficient condition derived by
combining `OriginTransfer` and `ResidualFormsProof`. It concerns a single
key in a fixed table.

* A proper self-dual presentation with normalized intertwining model is
  sufficient. Compatibility in ALIR already supplies the matching of
  occurrences with the irreducible summands of induction.
* Alternatively, take one proper induction with arbitrary general linear
  blocks. `OriginFormula` requires a normalized model, the ordinary
  induction trace calculation on the residual support (including
  admissibility and finite generation), and comparison at the residual
  Arthur element on tests supported on the identity component. The latter
  includes the finite-sum character hypotheses for matching families of
  size different from one.

`origin_of_removal` implements the choice when the parameter is non-tempered
and fails the distinct-good condition. Under `PairRemoval` a single pair
suffices. If the removed block is self-dual, use its presentation and the
supplied normalization. Otherwise use the supplied `OriginFormula`.
`OriginFormula.of_chart` constructs this second input using `MatrixChart`,
unimodularity, the ordinary parabolic trace formula and `OriginTests` for
the resulting constant term. The more extensive data of `OnePairCharts`
also imply the criterion by restriction of the transfer tests.

For a p-adic Weil group `LocalSystem.unitary_of_origin` assumes the lower
degree conclusions, `TowerStrings` and the current relations at this key.
By `proper_ind_unitary` the general linear strings and the smaller packet
supply positive forms on the normalized inductions. In the first case
`unitaryMembers_of_ind` pulls these back to the assigned summands. In the
second, admissible unitary semisimplicity and the trace calculation give
the unmarked splitting. ECR2 is available from the current relations and
strict descent for the residual key. `OriginTests.unitary` now applies.
This proves unitarity without deriving any further marking or determinant
action in the second case.
