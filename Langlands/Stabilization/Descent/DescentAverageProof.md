# Proof of the evaluations of the transfer sum

`Langlands.Stabilization.Descent.descentAverageEvaluation` proves
`DescentAverageStatement` of `Langlands.Stabilization.Descent.DescentAverage`.
The argument follows Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.6.9, VII.7.2, VII.7.16 and the opening of VII.8.1.
It is a direct calculation from the hypotheses of the statement and results of
Mathlib; it uses three private lemmas of the module.

## Empty rational fibre

The private lemma `transfer_sum_zero` proves $\Delta=\sum_{j\in J}\delta_j=0$
when $D$ is empty. If $J$ is empty, $\Delta$ is the empty sum. Otherwise choose
a base point $j_0$ of $J$ and the equivalence $e\colon P_0\simeq J$ that the
ratio hypothesis attaches to it, so that $\delta_{e(p)}=\chi(p)^{-1}\delta_{j_0}$.
Suppose $\Delta\ne0$. For every $y\in P_0$, rewrite $\Delta$ as a sum over $P_0$
through $e$ and reindex it by left translation $x\mapsto yx$: since $\chi$ is a
homomorphism, this gives $\chi(y)^{-1}\Delta=\Delta$, and cancelling
$\Delta\ne0$ gives $\chi(y)=1$. The character is therefore trivial, and the
lifting hypothesis (with $J$ nonempty) gives an element of $D$, which
contradicts the emptiness of $D$.

## The first evaluation

The two eventual hypotheses on the finite set $W$ of places are intersected
(`filter_upwards`); the vanishing hypothesis for empty $J$ is first restated as
an eventual implication, which holds trivially when $J$ is nonempty. For such
a $W$ the proof shows $\Delta f=R\cdot\mathrm{descentAverage}(a_W)$ for every
$D$, not only nonempty $D$:

- if $D$ is empty, both sides vanish, by the preceding section and because the
  outer sum of `descentAverage` is empty;
- if $J$ is empty, $\Delta$ is the empty sum and the double average vanishes by
  hypothesis;
- otherwise the equivalence $P_0\simeq J$ gives $|P_0|=|J|$, so
  $R=|J|/|D|$. For each pair $(d,u)$ the replacement identity and the
  comparison $\delta'_j=\omega(s(W,d,u)h[W,d])$ give
  $\Delta f=|J|\,a_W(d,u)$. The private lemma `normalized_double_sum` sums this
  constant equality over each local quotient $U[W,d]$ and then over $D$,
  cancelling $|U[W,d]|$ and $|D|$ in turn; both are nonzero because the sets
  are nonempty.

The first conclusion is this identity restricted to nonempty $D$.

## The Tamagawa weights

For the second conclusion, substitute the first evaluation, unfold
`descentAverage` as the sum of the $m_d(W)$ and distribute the scalar $R$, cast
from $\mathbb R$ to $\mathbb C$, over the outer sum. In the term indexed by $d$
replace $R$ by its given value $C^{-1}\tau_d r_d^{-1}l_d v_d^{-1}$ and
reassociate the product.

For the third, again substitute the first evaluation and combine the scalars
$Cc$ and $R$. A term indexed by $d$ makes $D$ nonempty, so
$R=|P_0|/|D|\ne0$. The private lemma `cancel_local_weight` deduces $C\ne0$ and
$l_d\ne0$ from the formula for $R$, since either vanishing would make $R$ zero,
and then cancels $C\cdot C^{-1}$ and, through $c=l_d^{-1}$, $l_d\cdot l_d^{-1}$:
$CcR=\tau_d r_d^{-1}v_d^{-1}$. When $D$ is empty both sides of the second and
third identities are zero, and the same rewriting proves them.
