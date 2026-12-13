# The power map and the rank-two Weyl factor

For $x\in\mathrm{GL}_2(F)$ in characteristic zero take the [parameters](KPRankTwoAffineTransfer.md) $p=(a,d)$ with $a=\operatorname{tr}(x)/2$ and $d=a^2-\det x$. Write $A,B$ for the top row of

$$
  \begin{pmatrix}a&1\\d&a\end{pmatrix}^n.
$$

Thus $B$ is `kpRankTwoSlope n p`. `RankTwoPower.pow_eq` proves

$$
 x^n=A I+B(x-aI).
$$

Indeed, the traceless part $Y=x-aI$ satisfies $Y^2=dI$ by direct calculation. The coefficients in $(aI+Y)^n$ are independent of $Y$, by induction with the recursion $(A,B)\mapsto(Aa+Bd,A+Ba)$. Using the displayed companion matrix then identifies them. `RankTwoPower.slope_zero_disc` gives $B=(k+1)a^k$ when $n=k+1$ and $d=0$ by upper triangular multiplication. `RankTwoPower.slope_zero_trace` gives $B=0$ when $a=0$ and $n$ is even by squaring the companion matrix.

## Discriminant

This calculation specializes `BaseChange.weylDiscriminant_fin_two` to the power map. Under $x\mapsto A I+B(x-aI)$ the polynomial $4\det x-(\operatorname{tr} x)^2$ is multiplied by $B^2$. Dividing by the new determinant proves `RankTwoPower.weyl_eq`. Applying the normalized absolute value and square root over a characteristic-zero nonarchimedean local field gives `kpRankTwoSlopeWeyl`, the proof of `KPRankTwoSlopeWeylStatement`,

$$
 \Delta(x^n)=\left|\frac{B^2(a^2-d)}{(a^2-d)^n}\right|_F^{1/2}\Delta(x).
$$

The identity holds for every natural exponent, including zero, without dividing by the original Weyl factor. This supplies a multiplier defined even on the repeated-root locus for local orbital transfer.
