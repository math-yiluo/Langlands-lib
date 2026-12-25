# Proof of individual descent and the stable induction step

The module proves `individualDescentLaws : IndividualDescentLaws`. The
argument follows Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.14(3)–(6), and the subtraction on p. 238. It
uses `descentGeometryLaws` (the proof of `DescentGeometryLaws`) and
`descentIndexLaws` (the proof of `DescentIndexLaws`).

Notation for a diagram `D`: $d(l)$ is `descentD D.G D.R D.M (D.L l)`,
$e_t(l)$ is `D.e t l`, the ambient weight $i_{M'}(G,G'_t)$ is
`endoscopicFactor (D.ambientElliptic t) D.m (D.ambientIndex t)`, equal to
$m/g_t$ at elliptic $t$ and to $0$ otherwise, and the Levi weight
$i_{R'}(L,L'_u)$ is `endoscopicFactor (D.leviElliptic l u) D.r (D.leviIndex l u)`.

## `coefficient_sum`

Fix a Levi $l$ and an elliptic label $u$ there. The claim is

$$ \sum_{t:\ \mathrm{project}_l(t)=u} i_{M'}(G,G'_t)\, e_t(l) = d(l)\, i_{R'}(L,L'_u). $$

If $d(l)=0$, the formula for `descentE` in `descentGeometryLaws` gives
$e_t(l)=0$ for every $t$, and both sides vanish. Otherwise `D.lifts` gives a
lift $s$ of $u$, so the fiber is nonempty. For each $t$ in the fiber, the
inclusions $G\le P_t\le M$ and $P_t\le L_l$ together with $d(l)\neq 0$ give
$P_t=G$ by `descentGeometryLaws`, hence $t$ is ambient elliptic by
`D.elliptic`. `D.centers` supplies a `DescentCenters` diagram realizing the
indices of $t$ and a bijection from the fiber of $t$ (which is the fiber of
$u$) to the projection kernel, so the kernel order $k$ equals the fiber
cardinality and is nonzero. The last clause of `descentIndexLaws`, applied
to this diagram, then gives

$$ |\mathrm{fiber}(u)|\, i_{M'}(G,G'_t)\, e_t(l)= d(l)\, i_{R'}(L,L'_u) $$

for every $t$ in the fiber. Every summand thus equals the same quantity
divided by the positive fiber cardinality, and the private lemma
`sum_equal_parts` sums the fiber. No common center diagram for distinct
lifts is chosen.

## `sum_terms`

For $X$ indexed by Levi labels,

$$ \sum_t i_{M'}(G,G'_t)\,\mathrm{terms}(X,t) = \sum_l d(l)\,\mathrm{lower}_r(l, X_l), $$

where $\mathrm{terms}(X,t)$ is `D.terms X t` and
$\mathrm{lower}_r(l,X_l)=\sum_u i_{R'}(L,L'_u)\,X_l(u)$ is
`D.lower D.r l (X l)`. The proof interchanges the sums over $t$ and $l$ and partitions $T$ by the
projected label $u=\mathrm{project}_l(t)$. A nonelliptic $u$ contributes zero
on both sides. For elliptic $u$ the inner sum multiplies the single vector
$X(l,u)$, and `coefficient_sum` identifies its coefficient.

## `identity_term`

Assume $t_0$ is ambient elliptic, $m=1$, `D.ambientIndex t₀ = 1`, every
projection of $t_0$ is elliptic, and $Y_t=\mathrm{terms}(X,t)$ at every
elliptic $t\neq t_0$. Subtract the two ambient sums. Each summand with
$t\neq t_0$ vanishes, by the hypothesis on $Y_t$ at elliptic $t$ and by the
zero weight at nonelliptic $t$. The summand at $t_0$ has weight $1$, and
since all projections of $t_0$ are elliptic, $\mathrm{terms}(X,t_0)$ is
$\sum_l e_{t_0}(l)\,X_l(\mathrm{project}_l(t_0))$. So the two sums agree
exactly when $Y_{t_0}$ equals that expression.

## `individualDescentLaws`

Expanding `endoscopicWeighted` on both sides of `formula`, the four
identities of `D.Matches` replace the ellipticity tests and center indices of
the transfers by those of the diagram, and `sum_terms` rewrites the right
side. Thus `formula` is equivalent to

$$ \sum_t i_{M'}(G,G'_t)\, Y_t = \sum_t i_{M'}(G,G'_t)\,\mathrm{terms}(X,t). $$

The first assertion follows by replacing $Y_t$ by $\mathrm{terms}(X,t)$ at
elliptic $t$; the weight is zero elsewhere. The second assertion is this
equivalence composed with `identity_term`.
