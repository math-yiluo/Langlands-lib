# The Witt tower of the two Jacquet derivatives

`JacquetTable.Realization T E` records a choice of parabolics, ranks and
segment models over the field `E` for a table `T`. The parabolics satisfy
`TableJacquetData.Tower`. The operators of `T` count the corresponding
Jordan–Hölder multiplicities in normalized Jacquet modules. No condition on
the support of intermediate powers inside the tempered packets is imposed.

The rank comparison used in AGIKMS, §§7.4–7.5, pp. 129–132
([arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3)), is a formal
consequence of these hypotheses. `TableJacquetData.Tower.rankChange` composes
the same-family and degree equations along the route of parabolics using
`RankChange.trans`. Each step decreases the standard degree by twice the GL
rank. Equal even orthogonal discriminants and equal unitary extensions are
preserved by transitivity.

For `Realization.single` the coefficient of the target code in the undivided
power is the factorial of its order. It is nonzero, so `Actual.reaches`
provides the route. The order-zero route gives equality of groups.
`Realization.ascend` composes this comparison for the successive full powers
at lengths $d,d+2,\ldots,d+2n$ of case (a), using the current multiplicity at
each step. `Realization.prev` uses the single power of order $m-1$ in case
(b). The conclusions are `RankChange` for the two keys, allowing equality.
Strict decrease for the specified induction steps additionally uses the
chain conditions and the dimension formulas of `JacquetBlocks`.
