# The centralizer of a Jordan block

Let $R$ be a commutative ring and let $n(t)$ be the upper triangular shear. The map `jordanCoordinates` is
$$
 R^\times\times (R,+)\longrightarrow \mathrm{GL}_2(R),\qquad
 (u,t)\longmapsto u I_2 n(t).
$$
The second factor is written using `Multiplicative` in Lean. The shear multiplication formula and centrality of scalars make this a homomorphism. The first row recovers $u$ and $ut$, giving injectivity.

The range is precisely the centralizer of $n(1)$. Comparing the first rows of $gn(1)$ and $n(1)g$ shows that $g_{21}=0$ and $g_{11}=g_{22}$. The upper triangular matrix lemma `diagonalUnit` makes $g_{11}$ a unit, so one may take $u=g_{11}$ and $t=u^{-1}g_{12}$. Conversely the displayed matrices commute with $n(1)$. The parametrization shows that the centralizer is abelian.

For a number field $F$, `jordanCentralizer` pulls back this range over the adeles to the determinant-norm-one group. For every $a\in F^\times$ it is the identity-twisted centralizer of the embedded `jordanElement a`, by `twistedCentralizer_jordanElement`. Indeed the principal embedding respects shears and sends $aI_2$ to a central element. This identifies a common subgroup for the Jordan orbital integrals.
