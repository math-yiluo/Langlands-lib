# Local change of variables for the regular power map

Let $F$ be a nonarchimedean local field, $n$ a natural number nonzero in $F$, and $x$ in $G=\mathrm{GL}_r(F)$ with $x^n$ regular semisimple. Give $G$ its Borel measurable structure and a bi-invariant Haar measure $\mu$. Write $P(g)=g^n$ and $L=\sum_{i=0}^{n-1}\mathrm{Ad}(x)^i$ on the matrix algebra.

`KPRegularPowerChangeStatement` asserts that there are open sets $U$ containing $x$ and $V$ such that $P$ takes $U$ bijectively to $V$ and
$$
 P_*(\mu|_U)=|\det L|_F^{-1}\,\mu|_V,
$$
where the absolute value is residue-normalized. This local calculation supplies the contribution of one branch when integrating the star pullback.

## Proof

`kpRegularPowerChange` uses the coordinates $g\mapsto gz^{-1}-1$ for $z=x$ in the source and $z=x^n$ in the target. In these coordinates the map is
$$
 Y\mapsto ((1+Y)x)^n x^{-n}-1.
$$
Before subtracting the identity, the expression for exponent $n+1$ is the product of the expression for exponent $n$ and $x^n(1+Y)x^{-n}$. Both factors are the identity at zero. Induction with the strict product rule therefore gives the strict derivative $L$ there. `isUnit_det_kpPowerLinearTerm` from `KPRegularPowerJacobian` makes this a linear equivalence.

Use the ultrametric norm on the finite matrix algebra from `FiniteAlgebraAnalyticNorm`. The strict derivative ball chart theorem gives a bijection from a sufficiently small closed ball onto its linear image, with the same pushforward of restricted additive Haar as the linear map. Both sets are open. Shrink the ball so that both sets lie in the affine image of a single compact open subgroup of units. By `unitsAffineHaar` and right invariance, the two coordinate maps transport the corresponding restrictions of $\mu$ to the same constant multiple of restricted additive Haar. The determinant scaling theorem `map_linearEquiv_residueAbsolute` now gives the formula after transport back to the group.
