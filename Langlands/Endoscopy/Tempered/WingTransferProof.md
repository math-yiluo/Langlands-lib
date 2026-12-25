# The generic coefficient from transfer for a connected split even wing

`Langlands.Endoscopy.Tempered.wingTransfer` proves
[`WingTransferStatement`](WingTransferStatement.md) at all of its universe
levels. The private lemma `wingTransfer_of_genericAction` derives the
statement from [`WingGenericActionStatement`](WingGenericActionStatement.md),
and `wingTransfer` supplies that hypothesis by `wingGenericAction`
([proof page](WingGenericActionProof.md)). The other inputs are the proved
statements `glCycleSource`, `cycleFactorTransfer`, `leviProductTransfer` and
`genericCoefficient`.

The argument is the connected split case of the comparison in Appendix D.2 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
pp. 181–182. It uses the paired operator convention of §1.10, p. 30, and the
product test calculation of Lemma 6.3.1, pp. 106–107. The Lean proof
follows the route below; it is not a transcription of the printed argument.

## The cycles are GL cycles

Let `Match i` be the relation `CycleMatch` generated on cycle $i$ by the
single-block relation `Single i` and the Haar measure $\mu_{0,i}$. For each
cycle, the first component of `glCycleSource` gives a numerical proper Levi
of the split even group of degree $2(m+1)$ whose block list is
$[c.\mathrm{finish.width}(C.\mathrm{pos}(i,0))]$. By the width hypothesis
this list is $[n_i]$, so $n_i$ is a member. The second component of
`glCycleSource`, applied with the induction hypothesis on tempered ECR1 in
smaller degree, the Whittaker line $\omega_{0,i}$, the block character source
`hsrc i`, the rotation formula for $\theta_i$ and the equivalence of
$\rho_i$ with the $(C.m_i+1)$-fold external tensor of $\pi_{0,i}$, gives
`IsGLCycle` for $\rho_i$ with the relation `Match i`.

## Continuity of the twists

Write $\delta=w.\mathrm{levi}$ and $\alpha=\beta\circ e^{-1}$. Every
element of the Levi is $e(a)$, the lift satisfies $\delta(e(a))=e(D(a))$, and
$\beta(D(a))_i=\theta_i(\beta(a)_i)$. Hence
$\alpha(\delta h)_i=\theta_i(\alpha(h)_i)$ for all $h$ and $i$. Taking
$h=\alpha^{-1}(\operatorname{mulSingle}_i a)$ writes $\theta_i$ as the
composition of continuous maps
$a\mapsto(\alpha\,\delta\,\alpha^{-1}(\operatorname{mulSingle}_i a))_i$, so
each $\theta_i$ is continuous. The last twist
$t_i=\mathrm{cycleTwist}(\sigma,n_i,C.\mathrm{sign}_i)$ is then continuous:
by the rotation formula it is the last coordinate of $\theta_i$ on constant
tuples. The product measures $\mu_i$ are Haar measures.

## Local matches from single-block transfer

For a cycle $i$ and a pair $(f,z)$ in `Match i`, `cycleFactorTransfer` is
applied to the orbit families $O,E$, the continuous twist $t_i$, the identity
chart of $H_i$ and the evaluation
$g\mapsto\sum_a q_i(a)\,\Theta_{\tau_{i,a}}(g)$, using the hypothesis
`HasSingleTransfer` at $i$. It returns a test $g$ on $Z_i$ with
$O.\mathrm{factorSum}(i,\gamma,f)=E.\mathrm{factorSum}(i,\gamma,g)$ for
every $\gamma$ and $\sum_a q_i(a)\,\Theta_{\tau_{i,a}}(g)=z$. The
evaluation of a finite weighted sum of linear maps is rewritten as the
weighted sum of their values.

## The identity on pure tensors

The character half of `leviProductTransfer` is applied with the single
inducing class indexed by `Unit`, weight one, the local matches above, the
measure hypothesis $\nu\circ\alpha^{-1}=\prod_i\mu_i$ and the formula for
$\alpha\circ\delta$. Its hypothesis is the assumed identity between the
twisted character of $A$ on $\alpha^*f$ and the product distribution
$\sum_{a}\bigl(\prod_i q_i(a_i)\bigr)\Theta_{\boxtimes_i\tau_{i,a_i}}(g)$
whenever the product orbital sums of $f$ and $g$ agree. After the sums over
`Unit` are simplified, its conclusion is: for tests $f_i$ with
$(f_i,z_i)$ in `Match i`,

$$
\operatorname{tr}\bigl(\pi(\alpha^*(\otimes_i f_i))A\bigr)=\prod_i z_i .
$$

This is the hypothesis `paired` of `WingGenericActionStatement`.

## Generic fixation and the coefficient

`WingGenericActionStatement` is applied with the relations `Match i`, the
GL cycle property, the pure tensor identity and the remaining geometric and
spectral hypotheses. Its last conclusion, applied to $R$, the splitting
$\Delta$ and the Whittaker and Jacquet hypotheses of the statement, gives
`FixesGeneric` for the self-map $T=w.\mathrm{selfMap}(\pi,R,A)$ on the
single summand indexed by `Unit`.

Finally `genericCoefficient` is applied with the Haar measure on the points
of the split group, the admissible induction $P.\mathrm{ind}\,\pi$ as the only
member, the distinguished index `()`, the rank-one hypothesis on its
Whittaker space and the fixation property. The condition on the other
members holds trivially because `Unit` has one element. Its conclusion
supplies diagonal entries $z$, a unique generic occurrence with entry one,
and a nonzero test $f$ with operator sum one. These are the three parts of
the conclusion of `WingTransferStatement`.

The cited PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
