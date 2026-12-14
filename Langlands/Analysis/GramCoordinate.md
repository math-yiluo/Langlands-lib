# The Fourier coordinate in the two-block Gram integral

For a scalar function $f$ that already includes the weight, `blockSwapGramLineValue f a` is the function on $\mathbb R^{\{0\}}$ given by
$$
x\longmapsto \overline{f(a+2\pi i x_0)}.
$$
The normalization and conjugation come from the single relative root in `blockSwapGramIntegrand_eq_contourWeight` in `GeneralLinearResidualBlockSwapGramTerms`.

`integral_blockSwapGramLineValue` uses the volume-preserving evaluation at the unique coordinate, moves conjugation through the integral, and substitutes $t=2\pi x_0$. The result is the conjugate of `verticalLineIntegral f a` divided by $2\pi$. This equality uses the total Bochner integral convention.

`integrable_blockSwapGramLineValue` gives an absolute integrability criterion for $f=WM$. Suppose $M$ is meromorphic and bounded by $B$ on this line and $W$ is continuous with $(1+|t|)^2 |W(a+it)|\le C$ there. Meromorphy ensures measurability. The product in the height variable is bounded in norm by the integrable function $CB/(1+|t|)^2$. Pulling back by the nonzero dilation and the coordinate equivalence preserves integrability.

`gramLine_shift_of_integral` takes a vertical integral identity with right edge $Wf$, left edge $WM$ at real part zero and residue term $2\pi i W(1)R$. Cancelling $i$ and applying the coordinate identity to both lines gives the Gram integral on the right as the Gram integral on the left plus $\overline{W(1)R}$. The contour shift itself is an input to this calculation.
