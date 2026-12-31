# Xu's principal transfer identity for a transported GL input

`PacketTable.transportXu` proves `PacketTable.TransportXuStatement` from
[LocalTransportLevi](LocalTransportLevi.md). For `Y : GLTransport D y x H`,
fix a finite virtual character $v$ whose realization agrees with `Y.inputTrace`
on every principal matching pair at `x`. For any such pair $(f,h)$ the theorem
identifies `Y.cuts f` with `J.realize (B.P x) 0 v h.val`. Both twisted
distributions use the chart and Haar measure at `x`. The argument places no
temperedness condition on the source `y` and also applies when `y = x`.

The calculation follows B. Xu, *On Mœglin's parametrization of Arthur packets
for p-adic quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), Appendix A,
pp. 946–948, diagram (A.1), Jacquet compatibility (A.2) and Proposition A.1
(A.3) (`xu-2017-moeglin-parametrization-pdf`, SHA-256
`ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).
Xu formulates the diagram for stable distributions on the endoscopic group.
Here `L.Jacquet` assumes the needed identity for every $v$ satisfying the
transfer condition above. All six Levi identities remain hypotheses.

## Expansion on matching tests

Write $N$ for the degree at `x`. For a reflection-stable cut $t$ let
$r(t)$ count the $j\in t$ with $j\leq\operatorname{roots}(N)(j)$. By
`Finset.sum_subtype`, the filtered sum `Y.cuts f` is the sum over the subtype
of stable cuts of $(-1)^{r(t)}$ times `Y.cutTerm t.val f`.

For each standard parabolic $m$, let $b(m)$ be the character of `L.indJac m v`
evaluated at $h$. Twisted induction evaluates the unsigned cut term by the
twisted Jacquet character at the twisted constant term of $f$. By `L.Descent`
this test matches the constant term of $h$ at $m_t(w)=$ `L.target t w` for
every $w$ in `L.Weyl t`. Applying `L.Jacquet` with these constant terms and
then `L.Induction` in reverse gives the unsigned value $\sum_w b(m_t(w))$.

## Regrouping by standard parabolic

The proof forms `LeviSubdivision.Rows` with these cuts, Weyl sets and targets,
ambient rank $r(t)$ and endoscopic rank `L.rank`. Its coefficient identity
`R.Signs` follows from `L.Signs` by congruence, since both filters count the
same fibre $m_t(w)=m$. The forward implication of
[`Rows.signs_iff_weighted`](LeviSubdivisionProof.md) applies this identity
to $b$ and gives

$$
\sum_t (-1)^{r(t)}\sum_w b(m_t(w))
= \sum_m (-1)^{\operatorname{rank}(m)} b(m).
$$

Indeed the coefficient of $b(m)$ on the left is the signed sum of the fibre
sizes in (A.3). The hypothesis `L.Dual J` identifies the right side with the
realization of the dual of $v$ on the connected test $h$.
