# The ordinary inner presentation in the mixed comparison

`Langlands.Endoscopy.CoTempered.MixedHeadOrdinaryStatement` is an internal reduction of the induction and Jacquet comparisons in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, pp. 132–137](https://arxiv.org/abs/2410.13504v3) in case (4c). Here the inner induction of the smaller mixed parameter is given by a presentation `b.p`.

Use a smaller pair `P`, scalar coordinates `A`, a Weil family `R` with `A.ρ = R.rep`, a diagonal presentation `p`, comparison rows, Jacquet data and the common `MixedHead.Auxiliary` inputs from `MixedHeadPlane`. Assume the order implications `MixedOrders.Results P R`, the standard range, binary temperedness and the packet and component temperedness inputs at the original degree. The lemmas used are `MixedHead.ApplicationLemmas`, the component table model and the top comparison.

`MixedHead.OrdinaryGeometry` specifies the extra hypotheses for this presentation.

* The ambient row is aligned on the marked generators. For every realization of the inner counts there is a reordering of the standard modules. The Jacquet table satisfies `Previous`, and the standard module relation implies the embedding relation.
* In good type there is a negative derivative model for the given swap. If the distinguished block is on another line or shorter than the bottom length, there are bounded segment models on the enlargement for the specified chains and full operator.
* In good type on the same line with distinguished length at least `t`, the marked segment data `MixedComponentTableAssembly.Line` are required for each preparation and each action with the given residual standard family. This uses the fiber of that preparation.

The conclusion is `MixedPlane.ComponentOrdinaryRows A P b`. For each realized triple of counts it gives the existence inputs and a row for the mixed family. At every finite action and pair of diagonal member temperedness proofs this row supplies both the orders and the realizations of the scalar calculation in the coordinates of `A`. The statement is conditional on the comparison source and the geometric models, including the two product inputs in their respective ranges.
