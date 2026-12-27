# Operator models for the mixed scalar step

`Langlands.Endoscopy.CoTempered.MixedPowerModelsStatement` supplies the two operator inputs of `MixedPowerRow.Models` in the setting of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, pp. 132–137](https://arxiv.org/abs/2410.13504v3). It uses the normalization at the identity parabolic of the smaller residual group to handle repeated labels in the trace comparison on the larger group.

For a given common field, tensor catalog, `StarPowerRow` and chain, `MixedPowerRow.Comparisons` asks for an actual Jacquet model for the table of the row. For every compatible choice of coordinates and smaller pair it requires the standard and Jacquet comparisons `MixedHead.Comparisons` on this table, together with `MixedPowerRow.Operators` for the smaller presentation `P.p`. The latter consists of three inputs.

* On the whole parabolic of `P.p.residual`, the identity Weyl extension acts by the pairing of each residual occurrence.
* Away from the split even endpoint the residual packet admits the determinant action if the group is even orthogonal.
* The given operators for `P.p` have an ordered lift realization in the common field.

Assume packet input at `G`, the trivial endpoint condition, a family of reflections and the ordered comparison implications from `MixedLeviOrdered`. The conclusion supplies the models used by `MixedPowerRowStatement`, including signed data and involutions of the paired extensions of `P.p`. This implication does not construct the lift realizations or the comparisons of standard modules and Jacquet modules. The strict degree decrease used in it is part of the smaller pair, so no extra condition on the chain is required here.
