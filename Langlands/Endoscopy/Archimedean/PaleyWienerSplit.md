# Real split translations and the fixed split quotient

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.2.1 (2), p. 443, give the compatibility of transfer with split translations, including the auxiliary character. IV.2.2, p. 444, uses the quotient by the split group. `PW.PaleyWienerSplitStatement` describes the passage from translation invariance to this quotient in elliptic Paley–Wiener coordinates. It is an analytic consequence of the estimates of IV.1.3, pp. 429–430.

For a family $f$ in the space for `uniformData n d`, `PW.IsSplitTranslate j t f g` means
$$
 g_i(z)=\exp(t z_j) f_i(z).
$$
Here $t$ is real and can have either sign. This is the transform multiplier for translation along one split direction with the corresponding choice of orientation. Such a $g$ exists uniquely for each $f,j,t$.

A continuous complex linear functional takes the same value on $g$ and $f$ for every such translation if and only if it annihilates all coordinate multiples (`PW.KillsCoordinates`). The useful implication for transfer is obtained by differentiating the multipliers in a common enlarged stage. Conversely, annihilation implies dependence only on the values at zero by coordinate division. This statement concerns the transform side and assumes no group transfer theorem.
