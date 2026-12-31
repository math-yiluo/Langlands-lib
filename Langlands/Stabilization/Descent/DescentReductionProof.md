# The double average and the three character restrictions

`Langlands.Stabilization.Descent.descentReduction` proves
[DescentReductionStatement](DescentReduction.md). It gives the conditional
argument for the average in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.7.1(3), p. 872, and VII.7.9, pp. 899–900
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The auxiliary set is fixed. The geometric comparisons, exact descent and
parameter hypotheses are inputs. Establishing them for all sufficiently
large auxiliary sets is a separate question.

## The inner sums

Write $z_d$ for `(Y d).value`, $z_*$ for `base.value` and $s_d$ for
`(L d).rep`. If $D$ is empty, unfolding `descentAverage` gives an empty
outer sum. This proves the first implication before introducing any base
term or parametrization of $D$.

For the second part, apply [descentAuxiliary](DescentAuxiliaryProof.md)
for each $d$. It supplies generation of $I$ by $M,V,s_d(U_d)$ and equality
of the actions of $\omega$ and $\omega_{\bar H}$ on $z_d$ over $V$.
Choose the resulting characters $\sigma_d$ of $U_d$. The identities used
for the weighted summands are
$$
 \sigma_d(u)=\frac{\omega(s_d(u))}{\omega_{\bar H}(s_d(u))},\qquad
 (L_d).\mathrm{summand}(u)=\sigma_d(u)\,z_d.
$$
This is the local comparison of VII.7.4, pp. 876–878.

## The maps out of the three factors

Let $\pi$ denote `R.project`. Extract $q_\infty:A\to Q_\infty$ and
$q_0:Q_\infty\to Q$ from `ExactDescent`, including the equality
$\operatorname{im}q_\infty=\ker q_0$ of VII.7.7, p. 888. Its open mapping
criterion applies by the topological assumptions and openness of
`imageGroup a b c`. Define $i_k$ by inserting the $k$th factor into the
product and then applying $\pi$. Evaluating
$$
 q_0(\pi(x_1,x_2,x_3))=a(x_1)b(x_2)c(x_3)
$$
on the three inclusions gives $q_0 i_1=a$, $q_0 i_2=b$ and $q_0 i_3=c$.

Assume for this step that $\omega=\omega_{\bar H}$. This gives the
compatibility, matching comparisons and component evaluations needed for
[descentTransfer](DescentTransferProof.md). The representative hypothesis
follows from $\mathrm{cls}(r_d)=e(d)$ and the formula for $q_\infty$ on
classes. Thus the theorem supplies a continuous character $\eta$ with
$$
 \eta(\pi(x_1,x_2,x_3))=\omega_1(x_1)\omega_2(x_2),\qquad
 z_d=\eta(q_\infty(e(d)))^{-1}z_*.
$$
The first formula gives the restrictions $\omega_1,\omega_2,1$ along the
same inclusions. The second is VII.7.8(5), p. 896.

## Nonvanishing and the empty parameter set

Rewrite the parameter hypothesis using $q_0 i_k$ in place of $a,b,c$ and
apply [descentVanishing](DescentVanishingProof.md). That theorem first
uses the inner sums to deduce character agreement from nonvanishing.
It can then use the preceding conditional comparison. The outer sum forces
$\eta$ to be trivial on $\operatorname{im}q_\infty$, so exactness and
openness allow it to descend and extend to $Q$. Surjectivity of `dual`
and the parameter hypothesis give a $j\in J$. Rewriting the restrictions
back along $a,b,c$ gives the required character of $p(j)$.

The same theorem gives $z_d=z_*$ for every $d$. Evaluating character
agreement at $s_d(u)$ makes $\sigma_d(u)=1$, so **every weighted summand**
equals $z_*$. The vanishing implication for empty $J$ is the second
conclusion of `descentVanishing`.
