# Changing the common conjugator in the two Weil lifts

In the comparison of the Weil representatives in Mœglin–Waldspurger
I.2, p. 31 and I.6.3(13), `WeilTorus.Words` separates the torus terms
$L_w,R_w$ of the two lifts and writes the second normalizer in coordinates
before a fixed conjugation by $g$. In these coordinates the endoscopic
normalizer $m_w$ includes the lift of the Weil element from the endoscopic
datum. The hypotheses are

$$
 p_w=L_wn_w,\qquad q_w=R_wg m_w w(g)^{-1},\qquad
 s=\rho(g)s_0\theta(\rho(g))^{-1},
$$

with torus embeddings implicit. Construction of these normalizers and
coordinates is separate.

Dividing $p_wq_w^{-1}$ by $L_w/R_w$ inside the torus leaves
$n_w w(g)m_w^{-1}g^{-1}$. Since conjugation by the torus factor $L_w$
is trivial on the torus, $n_w$ induces the same twisted action as $p_w$.
Replacing $g_0$ by $g=tg_0$ therefore multiplies the remainder by
$t^{-1}w(t)$ in torus coordinates. `point_change` computes the change of
the adjoint point by $d(t)$ from the same substitution and the commutation
of the old point with the image of $t$.

Finally suppose the remainder for $g_0$ is $x/u$, that $L_w/R_w=S\chi$,
and that an external correction $D$ satisfies $SD=u v^{-1}w(v)$.
`corrected` cancels $u$ and $\chi$ and obtains
$(p_wq_w^{-1}/\chi)D=x(tv)^{-1}w(tv)$ in torus coordinates.
