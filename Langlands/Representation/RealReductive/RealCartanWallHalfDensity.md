# Half-density and the Weyl denominator on an open side of a real wall

This module relates the exponential slice normalization of `RealCartanRankOneSliceClass` to the complex Cartan numerator used for wall comparison, as in Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–436. Use a split real root triple at a rank-one wall $b$, assume the Harish-Chandra class and the splitting of the conjugation difference there, and let $L$ be the normalization of the slice chart.

Write $M$ for the block normalization of `HarishChandraExponentialSliceJacobian`. The positive quantity `rankOneWallScale` is $s=\sqrt{|\det(L^{-1}M)|}/2$. For the point $g=b\exp Y$ with central and triple coordinates $(z,u,v,y)$ and $|uv+y^2|=t^2$, $t>0$, `smul_weightedSliceValue_eq_weyl` gives
$$
t\sqrt{\sigma_L(Y)}\,\theta(g)=s\sqrt{|D(g)|}\,\theta(g).
$$
Here $\sigma_L$ is the exponential slice density at zero orbit coordinate. The proof takes nonnegative square roots in the discriminant identity of `RealCartanRankOneDiscriminant`.

For `eventually_weightedSliceValue_eq_numerator` assume connectedness and full zero group. Take continuous triple coordinates depending on $t$, vanishing at zero and satisfying the quadratic identity above, and a continuous parametrization in a theta-stable Cartan giving the same group points for $(z,t)$. This allows the Cartan on either side of the wall. Local regularity off the null cone from `RealCartanRankOneRegular` gives a small open half-ball $t>0$ on which the discriminant never vanishes. The half-ball is convex and nonempty. The ratio of the complex denominator to the positive square root of the absolute discriminant is therefore constant and nonzero by `CartanSliceDenominatorSquare`. Dividing $s$ by that constant gives the factor relating $t$ times the weighted value to the complex numerator throughout this half-ball.
