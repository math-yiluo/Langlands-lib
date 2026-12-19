# A pure matching tensor from regular germs and spectral cutoffs

`Langlands.Endoscopy.Outer.pureTransfer` proves the published
`PureTransferStatement.{u, v}` of
[PureTransferStatement](PureTransferStatement.md), with the two universes kept
independent. The statement's companion page gives the meaning of the three
orbital families, of `Laws`, `StableLimit`, `Transfers` and `Matches`, and the
intended specialization to descent for even orthogonal groups. The present
file is an internal deduction from those hypotheses. It uses only the
linearity of the distributions, limits of complex sequences and set
indicators. It proves no group transfer, germ expansion or limit formula:
those are hypotheses of the statement.

Throughout, $I_t$ is the orbital functional `orbital t` of one family, $M$
its distinguished regular nilpotent integral (`nil.regular`), $M_j$ the
other nilpotent integrals (`nil.other j`), $a$ the leading germ (`leading`),
$a_j$ the remaining germs (`remaining j`) and $S_k$ the small set of depth $k$
(`small k`).

## Ray limits on the source

`Germs.stableLimit_of_transfers` proves `A.StableLimit ray` from
`B.StableLimit ray`, `C.StableLimit ray` and `A.Transfers B C`. For a test
$f$ on $X$, transfer gives tests $g_1,\dots,g_m$ on $Y$ and
$h_1,\dots,h_m$ on $Z$ with
$$I^A_t(f)=\sum_j I^B_t(g_j)\,I^C_t(h_j)\quad\text{for every } t.$$
The stable limits supply complex numbers $c_j,d_j$ (chosen by `choose`)
such that $I^B_{\mathrm{ray}(t,n)}(g_j)\to c_j$ and
$I^C_{\mathrm{ray}(t,n)}(h_j)\to d_j$ for every $t$. Rewriting the sequence
$n\mapsto I^A_{\mathrm{ray}(t,n)}(f)$ by the transfer identity, the product
and finite-sum rules for limits (`Tendsto.mul`, `tendsto_finsetSum`) give the
limit $\sum_j c_jd_j$, which does not depend on $t$.

## The leading germ is identically one

`Germs.leading_eq_one` assumes `A.Laws ray`, `A.StableLimit ray` and
`A.leading split = 1`, and proves `A.leading t = 1` for every `t`. It is
applied to each of the three families.

Let $f$ be the separating test of `Laws`: $M(f)\ne0$ and $M_j(f)=0$ for all
$j$. Let $c$ be the ray-independent limit of its orbital values. For any
parameter $s$, the expansion law holds for $f$ at all sufficiently large
depths; `Filter.Eventually.exists` fixes one such depth $k$. The ray from
$s$ eventually lies in $S_k$, and there
$$I_{\mathrm{ray}(s,n)}(f)=a(\mathrm{ray}(s,n))M(f)+\sum_j a_j(\mathrm{ray}(s,n))M_j(f)
=a(s)M(f),$$
using the constancy of $a$ along rays and $M_j(f)=0$. So the sequence is
eventually equal to the constant $a(s)M(f)$, and uniqueness of limits in
$\mathbb C$ (`tendsto_nhds_unique_of_eventuallyEq`) gives $a(s)M(f)=c$.
Taking $s=t$ and $s=\mathrm{split}$ gives $a(t)M(f)=a(\mathrm{split})M(f)=M(f)$,
and cancelling the nonzero $M(f)$ gives $a(t)=1$.

## Isolating tests and truncation

`Germs.exists_isolates` rescales the separating test $f$ to $M(f)^{-1}f$.
Linearity gives regular integral $M(f)^{-1}M(f)=1$ and other integrals
$M(f)^{-1}\cdot 0=0$, so the rescaled test satisfies `Nilpotents.Isolates`.

`Germs.eventually_orbital_eq_one` assumes the germ laws, a leading germ
identically one and an isolating test $f$. Then for all sufficiently large
$k$ and every $t\in S_k$, the expansion reads
$I_t(f)=1\cdot1+\sum_j a_j(t)\cdot0=1$.

`Germs.isolates_truncate` records that `truncate k` preserves the regular
and all other nilpotent integrals, hence preserves isolation.
`Germs.orbital_truncate_eq_indicator` assumes $I_t(f)=1$ for every
$t\in S_k$. The truncation law gives
$I_t(\mathrm{truncate}_k f)=\mathbf 1_{S_k}(t)\,I_t(f)$ in the form of
`Set.indicator`, and a case split on $t\in S_k$ identifies this with
$\mathbf 1_{S_k}(t)$, the indicator of $S_k$ applied to the constant
function one.

## Assembly

`pureTransfer` introduces the hypotheses of the statement. It obtains
`A.StableLimit ray` from `Germs.stableLimit_of_transfers`, then applies
`Germs.leading_eq_one` to $A$, $B$ and $C$, and takes isolating tests
$f,g,h$ on $X,Y,Z$ from `Germs.exists_isolates`. The three
"sufficiently large depth" conditions of `Germs.eventually_orbital_eq_one`
are combined with `Filter.Eventually.and`, and `Filter.Eventually.exists`
chooses **one** common depth $k$ for all three. The tests are
$$\mathrm{truncate}^A_k f,\quad \mathrm{truncate}^B_k g,\quad \mathrm{truncate}^C_k h,$$
which are isolating by `Germs.isolates_truncate`. For each $t$ their orbital
values are $\mathbf 1_{S^A_k}(t)$, $\mathbf 1_{S^B_k}(t)$ and
$\mathbf 1_{S^C_k}(t)$. The intersection hypothesis
$S^A_k=S^B_k\cap S^C_k$ and `Set.inter_indicator_one`, i.e.
$\mathbf 1_{S\cap T}=\mathbf 1_S\mathbf 1_T$, give
$$I^A_t(\mathrm{truncate}^A_k f)=I^B_t(\mathrm{truncate}^B_k g)\,
I^C_t(\mathrm{truncate}^C_k h)$$
for every $t$, which is `Germs.Matches`.

## Provenance

The argument is the one sketched in the section "Conclusion and argument" of
[PureTransferStatement](PureTransferStatement.md): propagate the ray-independent
limits through finite sums and products, identify the leading germs with the
separating tests and the split ray, choose one common depth before truncating,
and apply the intersection law to the whole comparison set. The literature
cited there (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §1.6, and Varma, §6.4)
motivates the statement; the present proof is an internal deduction and does
not follow a published proof.
