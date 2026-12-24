# Unnormalized product on a real rotation orbit

`Wall.RealKernel` calculates the scalar of two opposite real root kernels on a trigonometric polynomial $F$ of degree at most $N$ satisfying $F(t+\pi)=(-1)^pF(t)$, with $p=0$ or $1$. This is the compact rotation calculation for a split one-dimensional real root. It uses the sine integral in `RealRankOneParity` and the finite products of `RealBlockMultiplierNormalization`. Centering both kernels at zero corresponds to using opposite radicals without a Weyl translation.

For $\Re u>0$, `integral_eq` applies to a scalar function with
\[
 f(\cot\theta)=(\sin\theta)^{u+1} F(\theta+t-\pi/2),\qquad 0<\theta<\pi.
\]
The absolute derivative of cotangent removes two powers of sine. The formula `angleIntegral_translate_eq_fourierMultiplier` evaluates the resulting integral as `value p N u F t`. This is the finite rotation multiplier translated by $-\pi/2$ and multiplied by
\[
 i^p\frac{\Gamma_{\mathbb R}(u+p)}{\Gamma_{\mathbb R}(u+p+1)}.
\]
`meromorphic_value` proves meromorphy along any analytic parameter using the entire reciprocal Gamma function and the finite rational products. `value_mem` keeps the degree bound.

For a generic parameter in the sense of `RealBlockMultiplier.IsGenericParameter`, `opposite` proves
\[
 \operatorname{value}_{-u}(\operatorname{value}_u F)(t)
   =\operatorname{realPair}(p,u)^{-1} F(t).
\]
The proof integrates the finite expansion term by term to read off each Fourier coefficient. Opposite rational factors cancel mode by mode. The shifts give $F(t-\pi)$, so parity cancels the factor $i^{2p}$. The remaining Gamma quotients are precisely the inverse of the real character contribution in `ArchimedeanWallDensity`. This calculation uses only the unnormalized integral. It does not identify a particular group's root coordinates or its inducing character.
