# A cuspidal line from the packet table

`InitialTableLineStatement` is a sufficient criterion for the
[bounded line comparison](InitialCut.md) used in the initial case of
AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Lemma 7.2.2 and §7.3, printed pp. 122–129. The same
weighted packet identity supplies both the general restriction on
characters and the two choices of sign when the line is absent.

Fix a table $T$, an induction tower $Q$ and a label $b$. For two
tempered good-parity occurrences $x,y$, `Addition` requires the given
Levi, the multiset equality $\phi_y=\phi_x+2[(b,1)]$ and a homomorphism
$q$ on full component groups taking matching generators to each other.
For every component element $c$ of the smaller packet the identity is

$$
\sum_j \langle c,j\rangle\, I_b[x_j]
= \sum_k \langle q(c),k\rangle\,[y_k].
$$

Here `atKey` varies the packet occurrence at the indicated key,
$[x_j]$ and $[y_k]$ denote basis elements on ambient irreducible labels,
and the natural induction counts on the left are complexified.

`Inputs` asks for such an addition from every eligible source whose
raised degree fits the cap, and to every eligible target containing the
pair. It assumes that labels within each occurring packet identify
exactly equal blocks, the packet pairing is bijective, and the presence
of $(b,1)$ implies eligibility. It also requires residual recognition
and unitarizability as in the [packet criterion](InitialPackets.md).

Under the degree bound, actual count identities, positivity of the
inducing rank, finite induction, cuspidal and reflected model hypotheses,
[exponent-zero series](InitialZero.md) and Levi lift conditions of that
criterion, one obtains all three fields of `InitialCut.Line`. In
particular, no separate choice of an isolated pair packet is needed.
