# The orbit on the centralizer for one face

`InnerOrbitStatement` gives a conditional construction of an
`IwasawaPiece`. It is derived from the height separation in Arthur,
*The local behaviour of weighted orbital integrals*, §6, (6.1)–(6.2),
pp. 250–252, applied to the modified weights of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. This module gives the statement without a proof.

## Translation of the retained weight

For a root set $R$, a Levi space $a$ and a face $V$, take two height
systems with positive orthogonal negatives, differing by a single vector
on all chambers. `RetainedTranslationStatement` says that their
`retainedWeight` values at $V$ agree, for arbitrary real modification
parameters. Only indices in the Levi roots of $V$ enter. The restrictions
to chambers above $V$ still differ by the same vector after modification.
One can use `RootHullStatement` for the family condition and the
translation formula of `RayStatement` on the Levi of $V$.

## Restriction of the orbit

Use the centralizer data $C$ with continuous homomorphism
$j:D(F)\to G(F)$ and a closed embedding $i:Y\to X$ intertwining
conjugations. The ambient orbit $P$ has the twisted unit test and a
character trivial on its compact level. Fix $g\in G(F)$, coarse height
data $T$ satisfying `CoarseIwasawa` at $Q$, a centralizer face $V$,
a coefficient $f:E\to\mathbb C$ and parameters $\alpha,t(h)$. The
centralizer roots and Levi space satisfy the root and Levi conditions,
and the negatives of the centralizer heights are positive orthogonal.
Define
$$
\begin{aligned}
\phi(y)&=P.f(g^{-1}i(y)g), & \omega&=P.\omega\circ j,\\
v_h(x)&=w_V(H_D(x),\alpha,t(h))\,
 f\big(H^T_Q(j(x)g)-H^T_Q(j(x))\big).
\end{aligned}
$$
Here $w_V$ denotes `retainedWeight` and $v_h$ is `innerWeight`.
The test is Schwartz–Bruhat by closed restriction of the compact open
unit coset. The character is locally constant. The stabilizer subgroup
$A$ is contained in the original centralizer Levi $M_D(F)$.

`InnerOrbitPieceStatement` assumes the parabolic measures $J$ and a
moving orbit $W_0$ on their Levi with its `Cover`. The chart radical
lies in the kernel of $\omega$ and the chart compact subgroup lies in
the centralizer level. The Levi character is the restriction of $\omega$,
and the test is `compactConstant` for $\phi$ and the coefficient
$k\mapsto f(H^T_Q(j(k)g))$. Assume the factorizations and radical
inclusions of `IwasawaPiece`. Generically near the identity require

* the ambient point to be $i(J.P.j(W_0.p(h)))$ and `LeviControl` at
  $J.P.j(W_0.p(h))$ for the original centralizer Levi,
* the parabolic Jacobian and the scalar relation of `IwasawaPiece`,
* the Levi weight at each $l$ to equal $w_V(H_D(m),\alpha,t(h))$,
  where $m=J.P.i(l)$.

Then there is a moving orbit $W$ on $Y$ with points $J.P.j\circ W_0.p$,
character $\omega$, test $\phi$, scalar $P.\delta$ and weight $v_h$,
satisfying `IwasawaPiece` for $J.r.\nu$.

For the reduction, the first factor of $v_h$ is left invariant under
$M_D(F)$ by retained translation. In the difference of coarse heights
both translation vectors cancel by compatibility of the Levi maps.
Intersect the centralizer level with the inverse image under $j$ of
$g K_G g^{-1}$. This compact open subgroup preserves the test under
conjugation and both weight factors under right translation. Thus
`LeviControlStatement` gives convergence at each admissible shift.
For $x=mnk$, the conjugate $mnm^{-1}$ lies in each radical above $V$,
so $H_D(x)$ there is $H_D(m)$. In the coarse decomposition of $j(mn)$
the radical contributes zero and the Levi height cancels in the
difference. This leaves $H^T_Q(j(k)g)$ since $j(k)\in K_G$.
Consequently the weight has the required product expression. The
existence of the Levi cover and the geometric chart conditions remain
hypotheses.
