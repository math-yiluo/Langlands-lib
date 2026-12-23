# Assigned swaps for a prescribed Jacquet table

`StarPowerRowStatement` is an internal comparison for the induction of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.2–7.6.

Assume the comparison implications `StarRowLemmas`, tempered input,
tempered pairing bijections, the spectral comparison in range and the
field and assigned family data `StarRowModels`. The label type must be
equinumerous with the Weil basis. On the bounded system, for any case
whose block basis is onto, one can first choose `StarRowLabels`. Every
Jacquet table with these labels and `Previous` then has a `StarPowerRow`
with exactly this table.

The row includes the good-parity conclusion at coincident tempered
labels, the assigned swap at the residual key, the inverse permutation
of the duality, the group and model comparisons for the inducing
representation, and the assigned ambient comparison when the marked
block has good type. The input table supplies the full derivatives.
This formulation admits a construction by divisibility on each source
packet separately. It imposes no divisibility condition on other
irreducible classes and does not by itself identify the operators as
actual Jacquet functors.
