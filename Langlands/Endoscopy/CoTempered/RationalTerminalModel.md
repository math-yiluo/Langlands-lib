# A rational operator model for the full terminal comparison

This is a consequence of the terminal construction of AGIKMS,
Appendix B, for the operator and summand calculations of §§6.1 and 6.3.
Let $H$ be the index-two subgroup, with a rational realization $E$.
Let $C$ be signed terminal data whose connected family matches $E$.
For an ambient root count $r$ and a fixed rank $t$, take a full
isomorphism
$$
e:T_{r-t} A \longrightarrow X.
$$
Assume that $A|_H$ has finite length and rank $t$. Examples of the
isomorphism come from the two exchanged-support comparisons in
`RationalFullOpposite`. Those comparisons test ranks on a first
constituent. The rank condition here applies to the whole restriction.

`Matches.target_finite` deduces finite length of $X|_H$ by composing the
inverse connected rank comparison, the inverse restriction isomorphism,
and the restriction of $e$. `Matches.operator` uses this proof and
`Matches.finiteRankIso` to make a `TerminalOperatorModel`.
`Matches.operator_natural` gives the square on every full intertwiner
between two such sources at rank $t$. Consequently `restrict_transport`
identifies the connected dual map with the restriction of the full
transport, even on maps mixing supports.

For the `AubertModel` construction we assume the connected natural
involutivity statement. `actionSquare` transfers the square through the
chart. `actionFaithful` applies the functor a second time to an equality
of images and cancels the square isomorphism. Given the auxiliary
induction functor, target operator and bijective source operator,
`Matches.operatorModel` uses this faithful action and the same total
comparison for all endomorphisms. `operatorModel_fullEndomorphisms`
then follows from stability of finite length under retracts and full
transport. No relation between the chosen target operator and the
transported operator is asserted here.

`Matches.terminalComparison_apply` identifies the comparison on vectors
with $e$ itself. In the more general `TerminalOperatorModel.asTerminal_apply`
the total comparison may involve a common character trivial on $H$.
In both cases composing with the connected identification simply cancels
its inverse.
