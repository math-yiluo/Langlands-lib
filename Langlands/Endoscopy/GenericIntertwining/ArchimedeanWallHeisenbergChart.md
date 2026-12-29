# A measured angle chart for a multipliable wall

This is an internal criterion for interpreting the unnormalized integral motivating the same-Levi operator in AGIKMS, Appendix A.6, p. 151. It extends the compact restriction calculation of `ArchimedeanWallComplexChart` to the chart $U$ in `ArchimedeanWallHeisenbergConvolution`.

Write $u=(z,\theta)$, $r_0=1+|z|^2$, $d=\log r_0-\log\sin\theta$ and $J=4r_0/\sin^2\theta$. Here $0<\theta<\pi$. For a central parameter $t=r_0\cot\theta$, $d$ is suggested by $\log|r_0+it|$ and $J$ by four times the absolute derivative in $\theta$. `angleMeasure` is defined directly by weighting planar volume times Lebesgue measure on this interval by `jac`, namely $J$.

For a Weyl lift $w$, `AngleChart` takes a compact homomorphism $r$ from $\mathrm{SU}(2)$, a split vector $H$, a coefficient $\sigma$ and an integer $m$. Its data are a measurable coordinate map pushing `angleMeasure` to the specified quotient measure, $\rho(H)=2$, and a factorization at each $u$ in the indicated interval. A representative $n$ of that coordinate in the target radical must satisfy

$$
n^{-1}w_{\rm rep}=r(U(u))\,b\,\exp(dH)\,a,
\qquad \sigma(b^{-1})v=e^{im(\theta-\pi/2)}v
$$

for some source radical element $a$ and some compact element $b$ of the source zero Levi, with the action formula for every $v$. The measure condition includes the factor four. The criterion does not assert the existence of these data for any group.

Combining $b$ with the compact factor gives height $dH$ by Iwasawa decomposition. For $s=\nu(H)$ and the weight of `ArchimedeanWallHeisenbergMoments`, the scalar identity is

$$
J e^{-d(s+2)} e^{im(\theta-\pi/2)}=4W_{m,s}(u).
$$

This follows by expanding complex powers on positive real bases. Taking norms gives `weight_eq`. Thus `integrable_weight` and the measure condition imply convergence throughout $\Re s>0$, which is open, giving `initial`.

`kernel` uses the same scalar identity with equivariance under the split part, the radical and $b$. The compact argument $k r(t'^{-1})$ for $t'\in\mathrm{SU}(2)$ becomes $k r((U(u)^{-1}t')^{-1})$ in the fixed picture. In `integral`, for a Borel quotient and $\Re s>0$, a continuous linear functional commutes with the realizing integral of a continuation. Pulling the integral back and using `kernel` almost everywhere gives exactly `convolution` at $t'$ on the compact restriction.
