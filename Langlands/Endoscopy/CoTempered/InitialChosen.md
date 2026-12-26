# The initial equation on a chosen Jacquet row

`InitialChosenStatement` is a conditional reduction of the initial case of
AGIKMS (arXiv:2410.13504v3), Lemma 7.2.2 on printed pp. 122–124 and §7.3
on pp. 126–129. Fix a packet case, its parabolics and a Jacquet table with a
swap. The conclusion gives `T.Previous` and, when the chosen representation
is almost supercuspidal, the common scalar equation `c.X.D.Equation`.
The ordinary and good-type comparisons use the same table.

`InitialChosen.Table` bounds the degrees of occurrences by `cap`. It asks
for tempered packet coverage only for codes whose group has degree at most
`cap`. This distinction matters for a table restricted by degree. The other
hypotheses give standard Levi and standard module data, MVW inputs,
admissibility, fixed discrete codes, absence transfer on reduced rows, and
separation and segments in the spectrum of the given family.

`InitialChosen.Routes` records the GL moves, Jacquet runs and models for
nonvanishing negative ascents between reduced rows satisfying the indicated
order and reachability conditions. It asks for full lines and the zero
derivative identity on lines with an occurrence of length one, and also
on the marked good-type odd branch missing that length in the residual
parameter. At residual gaps and on the marked good-type odd branch with
the whole line absent, the hypothesis is commutation with the **full**
induction `R.A b`. This passes to the operator retained in range. Movement
is required only on nonzero retained columns at isolated discrete inputs.
The rank-one comparison uses splitting at a constituent of the retained
column. A discarded column is zero, so it supplies no such constituent
and requires no extension of its parameter. The input to the isolated
exchange is [InitialRankOneOnSupport](InitialExchangeOnSupport.md), as
supplied by [the alternating identity](InitialAlternating.md).

The reduction assumes the Jacquet projection statement, field models and
packet coordinates, presentations and exchange, compatible labels and
signs, swaps at Arthur dimension one, the double-dual and cuspidal trace
identities, duality on codes and the good-type ambient comparison. For
each compatible choice of segment labels in the almost supercuspidal case
it also assumes negative models on the chosen parabolics with a tower and
the stated routes. The reduction leaves existence of these data open.
