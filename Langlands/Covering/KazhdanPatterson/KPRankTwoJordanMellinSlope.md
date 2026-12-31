# Vanishing slope of the exceptional Jordan term

`jordanMellinIncrement` is the signed change $M(r+c)-M(r)$ in the
exceptional sum `jordanMellinRemainder` when the cutoff shifts by $c$.
`tendsto_jordanMellinRemainder_add_sub` proves that for any fixed real
$c$ this change tends to zero as $r\to\infty$. This conclusion requires no
translation bound on the covering test. Each compact average is continuous
with compact support, and local failure of the power condition implies
nontriviality of the twist on norm-one idèles. Thus
`tendsto_jordanTwistedMellin_add_sub` applies termwise.

If $dM(r)-ra\to b$, subtract the same estimate at $r+1$ and $r$.
The difference of the Mellin terms tends to zero, forcing $a=0$.
Consequently, if $P(r)-dM(r)\to e$ and $P(r)-ra\to b$, then $a=0$,
$P(r)\to b$ and $dM(r)\to b-e$. The proof works for any complex $d$,
including zero.
