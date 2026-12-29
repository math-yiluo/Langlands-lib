# Induction by transposition of normalized constant terms

`PacketTable.Transfers.orderedInduction` proves the conditional criterion
[`OrderedInductionStatement`](OrderedLevi.md). Fix an ambient cut $p$ and a
Weyl class $z$ above it. Let $(q,r)$ be the ordered pair of cuts selected
by `rows.target p z`. Suppose $U$ transfers $T$ on the corresponding
Levis in the sense of `IsTransfer`.

Take a supported ambient test $f$ matching an ordered pair $t$. Write
$t_+,t_-$ for its two tests at the selected keys. By `PreservesSupport`,
the normalized constant term $f_p$ has the required Levi support. Applying
`IsTransfer` thus leaves only the matching of $f_p$ with
$(t_+)_q\otimes(t_-)_r$.

Fix a Levi parameter $\gamma$. The two equations in `Descent` express the
orbital values at $\gamma$ as finite sums with the same coefficients
$c_\delta$. The forward implication of `Realizes` gives
$F_\delta(f)=S_\delta(t_+\otimes t_-)$ for every ambient parameter $\delta$.
Multiplying each equality by $c_\delta$ and applying `Finsupp.sum_congr`
gives equality of the two sums. This proves Levi matching for every
$\gamma$, hence
\[
 U(f_p)=T\bigl((t_+)_q\otimes(t_-)_r\bigr).
\]
The argument works separately for each $p,z$ and assumes the orbital
descent formulas for that class.
