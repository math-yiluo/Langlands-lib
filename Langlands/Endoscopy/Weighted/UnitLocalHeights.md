# Chamber heights for a unit relative discriminant

Let $M$ be the Levi of a local family $U$, with integral model data $h$ and regular parameter $b$. For a cocharacter $\nu$ whose centralizer $L$ contains $M$, write $x_c$ for the point of the face Levi above the ambient Lie element $X_c$ in rational class $c$. With $D$ denoting `lieDiscriminantFactor`, `FaceUnitRatio` requires
$$
 D_L(x_c)/D_G(X_c)\leq 1
$$
for every $c$. This is the bound used in the unit case of local descent. The definition `UnitRatio` uses the cocharacter of chamber zero, which has centralizer $M$.

The argument derives the chamber height condition from the integral radical calculation. If $\operatorname{Ad}(g^{-1})X_c$ belongs to the integral Lie lattice, factor $g=ltk$ by `cellDecomposition`, with $l$ in the face Levi, $t$ in its unipotent radical and $k$ integral. The image of $x_c$ is $X_c$, so `ToralCell.integral_of_factor` shows that $t$ is integral. Absorbing it into $k$ gives `face_factor_of_unit`. In the distinguished chamber, identifying the centralizer with the image of $M$ gives `levi_factor_of_unit`.

Thus under `UnitRatio` we can write $g=mk'$ with $m\in M(F)$ and $k'$ integral. Every chamber height is the same lift of the valuation height of $m$, by right invariance and the translation law. At any quotient point with nonzero local density, its chosen representative satisfies the required lattice membership because the orbit function evaluates the unit test there. This works for arbitrary complex class coefficients. Consequently `constantHeights_of_unit` holds, and `leviBlock_value_of_unit` gives the unweighted mass at the bottom Levi and zero at every other Levi by `LeviBlock.value_of_constant`.
