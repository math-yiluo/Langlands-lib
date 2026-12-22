# Two tests for descent

In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.14, pp. 233–234 and 236, the definition of $e$ and the passage
from (3) to (4) use complementary split components. `DescentGeometryLaws`
spells out the underlying Euclidean geometry for the convention of
`GMFamily.dDescent`. Here $G,M,L,R$ denote the split subspaces, with
$G\subseteq M,L\subseteq R$.

The coefficient $d$ measures the sum of the normal spaces to $M$ and $L$ in
$R$. It is nonzero precisely when $M\cap L=G$ and $M+L=R$. Equivalently,
$M\cap G^\perp$ and $L\cap G^\perp$ are complementary in $R\cap G^\perp$.
Thus the formula for $e$ as $d$ divided by the center index holds also in
the vanishing case. The identity uses Lean's total division convention,
with finite center index in the nonzero case of the application.

The assertion about $P$ gives the implication for ellipticity used on p. 236
once the endoscopic split components for $M$ and $L$ have been identified.
The inclusions of $P$ between $G$ and both Levi subspaces force $P=G$
when $d$ is nonzero.
