# The smaller packet in the common field range

In the induction for the scalar equation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5,
pp. 129–132, the inducing packet changes and the same GL block is restored.
`JacquetRank.membership` gives the three conclusions used in
[`JacquetInduction.blocks`](JacquetInduction.md) for every selection at the
smaller inducing occurrence.

Start with a case in the scope of a local system and a fixed common field.
Assume a one-block rank comparison, strict decrease of the residual standard
degree, and a target on the same table labels as the original row.
`JacquetRank.FieldSource` requires the new source to use the same Weil and
segment representatives as the common field, expressed by heterogeneous
equalities. The result also takes the standard range, the exchange of the
two special linear factors at the smaller residual key, linear independence
of the block traces there, and the field, complete reducibility, tensor
and swap-label implications.

* `ambient_lt` cancels the two equal contributions of the retained GL block
  in the degree formulas. Hence the new ambient degree is strictly below
  the bound of the original case.
* `ambient_co` tests co-temperedness one block at a time. The swap gives
  trivial Deligne action on the new residual blocks. The original ambient
  key gives it on the retained GL block, and self-duality gives it on the
  other copy. The common field models transport these tests between keys.
* `noBad` compares the cardinalities of the full multisets under exchange.
  The target identifies the two good index sets, and the tempered side has
  empty bad part. Consequently the co-tempered side has empty bad part too.

The selected factors change only the inducing parameters and their degree.
Transport along the factor and base identifications preserves the place,
additive character and measure. The source equalities then put the selected
mark in the common field domain. The field implication supplies good blocks,
using invariance of the form sign under the rank change. Finally the original
row gives tempered labels in the selected Weil coordinates, with names
transported along the factor identification. These arguments apply once the
smaller presentation, target and selection have been constructed.
