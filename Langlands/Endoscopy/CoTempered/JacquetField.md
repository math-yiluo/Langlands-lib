# The inducing row of the smaller packet on the common field

The two induction steps in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5,
pp. 129–132, retain the distinguished GL factor and change the classical
factor by a derivative. `JacquetField` collects the lower-rank data used in
both steps. Its input `D` is a one-block presentation with residual key
equal to the transpose of the tempered derivative occurrence `τ`. The
inducing occurrence of its `JacquetTarget` is used for the source, counts
and membership tests. The target recovers `τ` under the assigned Aubert
family and records the exchange of the two SL₂ arguments in the traces.

`JacquetField.ofRow` works with the common field, row models, row labels and
an identification of the table labels. It assumes the field, complete
reducibility, tensor, catalogue, exchange, swap-label and source statements,
the standard range, and a hypothesis on standard modules. The latter
supplies a realized count and standard row for each inducing occurrence
once the smaller ambient key is in range. It requires the retained cuspidal
line and the existence inputs at that row.

The strict decrease of the residual degree bounds `τ`. The block exchange,
component comparison, independence of traces and tempered labels then give
coordinates for the assigned row of the residual key. Applying
`JacquetPreimage.target` fixes the inducing occurrence before any choice of
standard row. The range lemma for `JacquetRetained.Smaller` permits that
choice. Its `source` theorem restores the prescribed GL data and identifies
the Weil and segment representatives with those of the common field.
Transitivity gives equality with the original Weil representatives on every
segment of the smaller multisegment. Finally `JacquetRank.membership` gives
scope, good blocks and tempered labels for every selection at this source.
The comparison of the two tempered tails and the Jacquet multiplicity
computations are separate conditions of `JacquetInduction`.
