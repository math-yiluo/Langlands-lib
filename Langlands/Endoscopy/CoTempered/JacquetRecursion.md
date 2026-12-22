# Jacquet induction in a local system

`JacquetRecursion` gives the hypotheses for the two Jacquet branches in `StarRecursiveModels` at a fixed local system, group, packet case, Jacquet table and swap. It implements the distinction between the two reductions of Lemma 7.2.3 and §§7.4–7.5 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 124–125 and 129–132.

Both conditions apply only outside the almost supercuspidal case and only when the derivative succeeds with the indicated residual parameter. In case (a) the ascent uses the full multiplicity $m$ and $(t-d)/2$ further steps. The hypotheses allow either a smaller presentation with `JacquetInduction` data, the original shape data and vanishing outside the support at each prefix, or the separate boundary model. In case (b) the predecessor uses $m-1$ with no further step. Its data require vanishing outside the support at that predecessor.

`JacquetRecursion.models` applies `JacquetInduction.modelA` and `JacquetInduction.modelB` with `c.blocks.weilFamily`. It retains the boundary alternative unchanged. The bottom-order rule for the predecessor uses `T.Previous`. The first witness model and the mixed lift enter as separate hypotheses. Together the four fields supply the recursive input of `StarRecursiveModelsStatement`.

The first of the three final universe parameters of `StarRecursiveModels` is `max g r`, the level of the negative induction family in `JacquetOccurrence.Packing`. The comparison parameters are `max g r` and `s₂` for case (a), and `s₂` and `s₃` for case (b).
