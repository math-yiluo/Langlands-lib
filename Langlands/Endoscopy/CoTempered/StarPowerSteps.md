# The four induction branches on actual Jacquet powers

`StarPowerStepsStatement` is a construction of the induction steps for
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.2–7.6.

Use the comparison and induction implications listed in the statement,
including `StarJointLemmas`, the table and row constructions, and the
bounded initial comparison. Assume tempered input, pairing bijections,
the spectral comparison in range, a common field with assigned Aubert
family and row models, and a label type equinumerous with the Weil basis.

On the degree restriction, `StarPowerModels` requires the geometric and
transfer data of `StarPowerGeometry` for each case with surjective basis
and chosen labels. On the prescribed row with the actual operators, one
choice of parabolics must support the following branches.

* In the almost supercuspidal case, `StarPowerInitial` supplies negative
  models, standard module moves, the bounded comparisons and the required
  line and Aubert derivative identities.
* Otherwise one has the first derivative model and the Jacquet recursion
  for cases (a) and (b), including the limiting endpoint in (a).
* In case (c) one has the comparison to a smaller packet in `StarPacketMixed`.

These assumptions give `StarPacketSteps` in the bounded system for the
original standard modules and range. This implication still requires the
geometric data and branch models. It does not assert an unconditional
scalar intertwining relation.
