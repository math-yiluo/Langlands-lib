# Relative determinant at an equisingular twisted Levi point

`EquisingularFactorLaws` is a determinant comparison for the equisingular condition and point normalization in Mœglin–Waldspurger, volume 1, II.1.2, pp. 185–186. It extends the formula in `SimultaneousTransfer.LeviDiscriminantStatement` to a connected twisted centralizer contained in the Levi, as needed for the local comparison in II.1.7(4), p. 199.

Let $j$ be the twisted inclusion of $M$ into $G$ in a rational parabolic chart, $y$ a rational twisted Levi point, and $A$ the action of $j(y)$ on the Lie algebra of the unipotent radical. Assume the inclusion of the identity component of the represented ambient centralizer factors through the Levi. Then $1-A$ is injective and both $m(y)=|\det A|_F$ and $J(y)=|\det(1-A^{-1})|_F$ are strictly positive. Here the absolute value is normalized by the size of the residue field. The moving determinants satisfy

$$D_G(j(y))^{1/2}=D_M(y)^{1/2}\,m(y)^{1/2}J(y).$$

At arbitrary $y$, $D$ denotes the absolute determinant of $1-\operatorname{Ad}$ on the quotient by its kernel, exactly as in `sqrtDiscriminant`. The equality does not divide by $D_M(y)$, which could be zero. For the orbital integral normalization one applies this result to the semisimple part of the Jordan decomposition. This statement concerns the factor at a single point.
