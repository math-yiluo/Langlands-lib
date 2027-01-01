# Open-cell maps in stages

In `Langlands.Aubert.General.CellChart` let $D$ be a chart in $G$ with
Levi coordinates $Z$, $K$ a chart in $G$ with coordinates $B$, and $J$ a
chart in $B$ with coordinates $Z'$. Write $T$ for pullback along the given
multiplicative homeomorphism $e:Z'\to Z$, and $i,r,\eta$ for `ind`, `res`,
`unit` of a chart. Assume $P_D\subseteq P_K$. The isomorphisms
$\alpha:i_D\to i_K i_J T$ and $\beta:T r_D\to r_J r_K$ are inputs.
`IsStageInd` specifies that $\alpha(f)(g)(m)$ is
$\delta_{P_K}(b_K(m))^{-1/2} f(b_K(m)g)$, with the inverse half character
written `factor`. `IsStageRes` requires $\beta([x])=[[x]]$.

`StageLevel` requires compact open subgroups $L\subseteq G,H\subseteq B$
which are opposite cell levels for $D,K$ at $L$ and for $J$ at $H$. It
requires $b_K(H)\subseteq L$ and $b_K^{-1}(P_D L)\subseteq P_J H$.
Write $v_D(L)$ for `D.volume L`, the volume of the intersection with the
Jacquet radical, and similarly for the other charts.

For any vector $t$ in $A$ admitting a direct section at $L$,
`stage_unit_apply` proves the following formula at $t$. If the displayed
ratio is a fixed $c$ for a family of such pairs cofinal in the $L$ coordinate,
`stage_unit` proves the morphism identity on every $A$.

$$
r_J r_K(\alpha_A)\circ\beta_{i_D A}\circ T(\eta_{D,A}) =
\frac{v_K(L)v_J(H)}{v_D(L)}\,
 r_J(\eta_{K,i_J T A})\circ \eta_{J,T A}.
$$

For the proof, `factor_eq_one` uses `closedHalfCharacter_eq_one_of_compact`
on $H$. Given a direct section $f$, put $F=\alpha(f)$ and $s=F(1)$.
The two inclusions for $b_K$ show that $s$ equals $t$ on $H$ and vanishes
off $P_J H$. Right $L$-invariance of $f$ gives $F|_L=s$. If $g$ lies outside
$P_K L$, each $b_K(m)g$ lies outside $P_D L$, so $F(g)=0$. This proves
`stage_sections`. Three applications of `CellChart.unit_apply` and the
projection formulas express both sides in terms of $[[F]]$. The two staged
volumes cancel. `CellChart.exists_isSection` then lets the levels depend on
$t$ in the proof of the morphism identity.

This is an internal calculation from `Connected.CellChart` and the compact
character lemma in `General.StandardLeviJacquetFiniteLength`. It applies to
either choice of parabolic orientation and makes no assertion about existence
of the isomorphisms or of compatible cofinal levels.
