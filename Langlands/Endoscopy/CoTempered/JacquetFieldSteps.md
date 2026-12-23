# Jacquet recursion on a matched packet row

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5,
pp. 129–132, pass to the occurrence selected by the derivative and restore
the original GL block. This module assembles the two branches of
`JacquetRecursion` for `StarMatchedRow`. The derivative orders record both
the bottom multiplicity and the number of subsequent single derivatives.
With $d=2x+1$ and $t=2y+1$, the orders in (a) are $m$ and $(t-d)/2$.
In (b) they are $m-1$ and zero. The two cases use `StarChain.CaseA` and
`StarChain.CaseB` from the alternatives of Lemma 7.2.3.

`JacquetField.Word` specifies a cuspidal representation on the selected
line, a run of Jacquet operators with the matched permutation, and the
packing data for the smaller standard module. For a selection in good type
it requires the two rows and their line data. The extra product comparison
is needed only for odd GL Arthur length with the GL line absent. This
packages representation-theoretic inputs for the use of Appendix C.5,
pp. 177–178. It does not assert their existence for all groups.

`Word.induction` uses the common duality to act with the same permutation
on both occurrences. The ordinary label identifies the cuspidal line.
Transport along the equality of label tables gives tempered block labels
for the selected occurrence. The applicable packing recovery, with the
odd predecessor rule in (b), then gives the tempered comparison by
`JacquetTail.compareA` or `JacquetTail.compareB`. The remaining fields of
`JacquetInduction` come from the matched row, the smaller `JacquetField`
and the local system. `JacquetOccurrence.outsideOfTransfer` obtains the
vanishing condition for a missing block from the transfer at that block.

`JacquetField.recursion` assumes the induction rules, standard range,
good parity of the original tempered tail, the original infinitesimal
identity and support of the ordinary and segment labels. It also assumes
vanishing outside the parameter, and family and determinant compatibility
at the actual derivatives. For each restored smaller presentation it uses
an assigned `JacquetField` and a `Word` at the indicated orders. In (a),
when a smaller presentation exists, `Original.ofLabels` gives the original
ordinary shape using the same Weil family. Otherwise `restoreA` forces GL
Arthur length one and the empty residual parameter, precisely where a
separate `JacquetEndpoint.Boundary` is required. In (b) `restoreB` always
produces the smaller presentation because one bottom block survives.
Both nonboundary cases apply `Word.induction` and retain the vanishing
needed at the intermediate or final occurrences. The resulting recursion
is an input to `JacquetRecursion.models`.
