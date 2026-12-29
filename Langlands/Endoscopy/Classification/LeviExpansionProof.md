# Jacquet traces on the indicated component

`PacketTable.componentExpansion` proves [ComponentExpansionStatement](LeviExpansion.md).
Fix the key $x$, representative $s$ and a test $f$ supported on the indicated
component. Replace $J$ by the duality of the given models. Its virtual
character uses the outer distribution precisely for an even orthogonal group
with $s$ outside the plus subgroup. In every other case it uses the inner
distribution. This is exactly the choice in `Models.Induction`.

Apply `Finsupp.induction_linear` to the virtual character. Both `Duality.realize`
and each `Cuts.levi p` are linear. Hence zero gives zero on both sides, and
the addition step follows by distributing the signed finite sum over addition.

For a single label $\pi$ with coefficient $c$, `Duality.realize_single` gives
$c$ times the selected model distribution at $f$. The support hypothesis now
allows `Models.Induction` to replace the distribution value by
`Cuts.alternating π f`. Write $H$ for `acting x s`, $\sigma_p$ for the
normalized Jacquet module of $\pi|_H$ at cut $p$, and $f_p$ for the
normalized constant term `Cut.constant` at that cut. The resulting expression is
\[
 c\sum_p (-1)^{\mathrm{rank}(p)}\Theta_{i_p\sigma_p}(f|_H).
\]
For each $p$, `Cuts.admissible` and `Cuts.induced` give admissibility of
$\sigma_p$ and $i_p\sigma_p$, respectively. The assumed
[induction character formula](LeviCharacter.md) therefore replaces the trace
by $\Theta_{\sigma_p}(f_p)$. Commuting $c$ past the sign gives the term
$(-1)^{\mathrm{rank}(p)}(c\,\Theta_{\sigma_p}(f_p))$.
By `Finsupp.linearCombination_single` this is exactly the summand of
`Cuts.expansion` for the given single label.
