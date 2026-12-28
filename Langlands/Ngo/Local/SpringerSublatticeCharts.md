# Open charts for Springer quotients by sublattices

`SpringerSublatticeChartsStatement` is a consequence of the bounded
representatives and finite overlap underlying Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.4, Proposition 3.4.1, p. 43. The assumptions
on the field and characteristic come from §1.1, p. 8 and the opening of
§3, p. 38.

Work over an algebraic closure $K$ of a finite field $k$. Fix a split
pinning with `GoodCharacteristic` (the characteristic exceeds twice the
Coxeter bound), a Springer comparison and an integral parameter regular
semisimple on the punctured disc. Take a finite type presentation of the
local Picard functor and a projective presentation of the affine Springer
fibre. Let the finitely generated torsion-free abelian group $\Lambda$
lift the Picard component group modulo torsion via $l$ in the sense of
`IsComponentLift`. Write $X$ for any scheme reduction of the fibre.

Given a quasi-compact subset $C\subseteq |X|$, there exist a quasi-compact
open $U$ containing $C$, automorphisms $t_i$ of $X$ inducing translation by
$l(i)$ on $K$-points for $i\in\Lambda$, and a subgroup $D$ of finite
index in $\Lambda$ with the following properties.

* The opens $t_i(U)$ cover $X$.
* For every subgroup $H\subseteq D$ of finite index in $\Lambda$, there
  is a compatible discrete action of $H$ on $X$ with a reduced proper
  scheme $Y$ representing the fppf action quotient. The quotient map
  $\pi:X\to Y$ is surjective and étale. Both $\pi|_U$ and every composite
  $U\hookrightarrow X\xrightarrow{t_i}X\xrightarrow{\pi}Y$ are open
  immersions.

In particular the displayed charts give Zariski local sections after
restriction to such a subgroup. The subgroup $D$ can depend on $C$.
This derived assertion leaves projectivity of the quotient open.
