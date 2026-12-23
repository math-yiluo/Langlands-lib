# The integral radical at a unit discriminant ratio

Consider the Levi and unipotent radical $U$ of a cocharacter of a hyperspecial model, and a Levi element $x$ satisfying `RationalLie.ToralCell`. Write $e$ for the inclusion on Lie algebras, $K$ for the integral points of the group and $\Lambda$ for the integral Lie lattice. Fix a Levi point $m$ and put $Z=e(\operatorname{Ad}(m^{-1})x)$. The radical Haar measure gives $U\cap K$ mass one.

`integralShift` is the set of $t\in U$ for which $N(t)=\operatorname{Ad}(t^{-1})Z-Z$ belongs to $\Lambda$. The change of variables `parahoricRadical`, applied to the indicator of $\Lambda$, gives this set volume
$$
\operatorname{ofReal}\left(\frac{D_L(x)}{D_G(e x)}\right),
$$
where $D$ denotes `lieDiscriminantFactor` and `ofReal` takes values in the extended nonnegative reals. The Lie radical measure is normalized to give its intersection with $\Lambda$ mass one. Since $N(t)$ lies in the Lie radical, lattice splitting shows that the conjugate is integral exactly when $Z$ is integral and $t$ belongs to `integralShift`. These are the two conclusions of `shift_volume`.

For integral $Z$ the shift set contains $U\cap K$, by invariance of the lattice under $K$. `shell_volume` therefore gives the volume outside this subgroup as the displayed volume minus one. The shift set is also invariant under right multiplication by the subgroup. If the discriminant ratio is at most one, it cannot contain any further left coset. Indeed, such a coset would be disjoint from the subgroup and also have mass one by left invariance. This is the elementary argument of `eq_subgroup_of_mass_le`.

Consequently `radical_iff` identifies integrality of the conjugate with integrality of both $Z$ and $t$ under the ratio bound. For a factorization $g=mtk$ with $k\in K$, `integral_of_factor` removes the rightmost integral point using lattice invariance, then uses equivariance of $e$ and `radical_iff` to deduce $t\in K$ from $\operatorname{Ad}(g^{-1})e x\in\Lambda$.
