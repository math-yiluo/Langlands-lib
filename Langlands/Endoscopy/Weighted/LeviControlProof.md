# Absolute convergence at a shifted Levi point: the proof

`Langlands.Endoscopy.Weighted.Unramified.leviControl` proves
[`LeviControlStatement`](LeviControl.md), the convergence criterion for the
inner integrals of centralizer descent motivated by Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2,
pp. 185–186 and II.1.5, pp. 194–196, and by Arthur, *The local behaviour of
weighted orbital integrals*, §6, pp. 250–251. The proof follows the sketch
on the page of the statement. Its two inputs are proved in the Library:

- `parabolicIncidenceStatement` in
  [`ParabolicIncidenceProof`](ParabolicIncidenceProof.md), whose first
  component is `CompactIncidenceStatement`;
- `leviFiberIntegrability` in
  [`UnitIntegrabilityProof`](UnitIntegrabilityProof.md), proving
  `LeviFiberIntegrabilityStatement`, together with the auxiliary facts on
  twisted spaces proved there.

Conventions: `B.conj g x` is $g^{-1}xg$, so the integrand
`twistedIntegrand B p Z hp ω hω f v hv` is
$Zg\mapsto f(g^{-1}pg)\,\omega(g)\,v(g)$ on $Z\backslash G$. Unpacking
`LeviControl` gives the Levi $M$ with $j:M\simeq H$, the measures
$O,R,L$ with `OuterMeasures O j R L`, the twisted space $Y$ of $M$ with the
maps $\iota:Y\to X$ and $\pi:Y\to D$, the radical $N$ with the element $t$
of `ContractingRadical`, the compact set $K_0$ with $G=HNK_0$, the point
$y\in Y$ and the central element $z\in M$ with $p=\iota(z\cdot y)$, and the
identity $\nu=R.\nu$.

## The inclusion $Z\subset H$

It is the field `sub` of `OuterMeasures`.

## Integrability

Fix the remaining data of the statement: $Z$ fixes $p$, $\omega$ is trivial
on $Z$, $f$ is a Schwartz–Bruhat test on $X$, $v$ is left $Z$-invariant,
and $K$ is a compact open subgroup with $\omega$ trivial on $K$, $f$
invariant under conjugation by $K$ and $v(mgk)=v(g)$ for $m\in H$, $k\in K$.
These are exactly the corresponding hypotheses of
`LeviFiberIntegrabilityStatement`, and the measure $\nu$ is $R.\nu$. Two
hypotheses of `leviFiberIntegrability` remain: a compact bound modulo $H$
and the integrability of the Levi fibers.

*The Levi map.* `isClosedEmbedding_of_left_intertwines` shows that $\iota$
is a closed embedding. It uses only that both twisted spaces are
topological, that $\iota(m\cdot x)=j(m)\cdot\iota(x)$ and that $H$ is closed
(the field `closed` of the orbit measure $O$). For $m\in H$ and $x\in Y$ put
$m'=j^{-1}(m)$ and $x'=m'^{-1}xm'$. Then $\pi(x')=\pi(x)$ by the
conjugation invariance of $\pi$, and
`twistedSpace_conj_of_intertwines` gives
$\iota(x')=j(m')^{-1}\iota(x)j(m')=m^{-1}\iota(x)m$.

*The compact bound.* `CompactIncidenceStatement` applies to $B$, $\iota$,
$\pi$, $H$, $N$, $t$, $K_0$ and the class $c=\pi(z\cdot y)$. Its hypotheses
are that $B$ is topological, the continuity of $\pi$, `ContractingRadical`,
`IsolatedRadical` at $c$, the previous paragraph, the compactness of $K_0$
and $G=HNK_0$. Take for $T$ the topological support of $f$, which is
compact. This gives a neighbourhood $V$ of $c$ for which the incidence set
`parabolicIncidence B ι π H (tsupport f) V` in $V\times H\backslash G$ is
compact. Its image under the second projection is a compact set
$T'\subset H\backslash G$. If $f(g^{-1}pg)\neq 0$ then
$g^{-1}\iota(z\cdot y)g$ lies in the support of $f$, so $(c,Hg)$ lies in the
incidence set, with witnesses $g$ and $z\cdot y$. Hence $Hg\in T'$.

*The Levi fibers.* Fix $g\in G$ and put
$\Psi(x)=g^{-1}\,\iota(z\cdot x)\,g$ on $Y$. It is the composite of left
translation by $z$, of $\iota$ and of conjugation by $g$, all closed
embeddings (`twistedSpace_isClosedEmbedding_left`,
`twistedSpace_isClosedEmbedding_conj`), so $\Psi$ is a closed embedding.
The function $\varphi_g=f\circ\Psi$ is locally constant, as a locally
constant function composed with a continuous map
(`IsLocallyConstant.comp_continuous`), and has compact support, as the
composite of a compactly supported function with a closed embedding
(`HasCompactSupport.comp_isClosedEmbedding`). So $\varphi_g$ is a
Schwartz–Bruhat function on $Y$. For $m\in M$,
`twistedSpace_conj_of_intertwines` and
`twistedSpace_conj_left_of_mem_center` (the element $z$ is central) give
$$
  (j(m)g)^{-1}p\,(j(m)g)=g^{-1}\iota\bigl(m^{-1}(z\cdot y)m\bigr)g
  =g^{-1}\iota\bigl(z\cdot(m^{-1}ym)\bigr)g=\Psi(m^{-1}ym).
$$
Hence the fiber
$Aq\mapsto f\bigl((j(m)g)^{-1}p\,(j(m)g)\bigr)\,\omega(j(m))$, with $m$ the
chosen representative of $Aq$, is the orbital integrand at $y$ of
$\varphi_g$ with character $\omega\circ j$. The last condition of
`LeviControl` makes it integrable for $L.\nu$.

*Conclusion.* `leviFiberIntegrability`, applied to `OuterMeasures O j R L`,
the point $p$, the data above, the compact set $T'$ and the fibers, gives
strong measurability and integrability of the integrand for $R.\nu=\nu$.
The second component is the conclusion.

Only the compact bound uses $K_0$, the decomposition $G=HNK_0$ and the two
conditions on the radical. The level $K$ is chosen with the test and the
weight and need not be related to $K_0$.
