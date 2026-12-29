# Central Fourier coefficient for a multipliable wall

This is an internal scalar calculation for the rank-one normalization in AGIKMS, Appendix A.6. The motivating Heisenberg coordinates have horizontal variable $z\in\mathbb C$ and central variable $t\in\mathbb R$, with denominator $1+|z|^2+it$. Rescaling $t$ by $1+|z|^2$ and using the cotangent angle leads to the following centered Fourier coefficient for $\Re s>0$.

$$
F_m(s)=\int_0^\pi (\sin\theta)^{s-1} e^{im(\theta-\pi/2)}\,d\theta .
$$

`centered` uses `RealRankOneFourier.modeIntegral` and the phase outside the integral. The lemmas `up` and `down` give

$$
(s+1\pm m)F_{m\pm1}(s+1)=s F_m(s).
$$

Indeed, multiplication of the integrand by $2\sin\theta$ adds the two neighboring modes in centered coordinates. The two-step Fourier recurrence from `RealRankOneParity` gives the second linear relation needed to solve for each mode.

For $m\in\mathbb Z$ and $e\in\{0,1\}$ of parity $m+1$, `constantMode` takes the continued real rotation factor of frequency $m+1$ times $4\pi/(s-m)$. The coefficient $4\pi/s$ below corresponds to the proposed horizontal integral with four times planar volume. `constantMode_eq` proves, for $\Re s>0$ and $\Im s\ne0$,

$$
C_{m,e}(s)=\frac{4\pi}{s} F_m(s+1).
$$

The proof uses `down` and the Gamma formula for the real rotation factor. For every nonreal $s$, `constantMode_opposite` gives

$$
C_{m,e}(-s) C_{m,e}(s)=
\left(\operatorname{inducedPair}(|m|,s/2)\operatorname{realPair}(e,s)\right)^{-1}.
$$

The phase at $-\pi$ cancels the parity sign in the real rotation product. The remaining rational factor comes from $(-s-m)(s-m)=|m|^2-s^2$. This includes $m=0$. The module also proves meromorphicity after analytic substitution and continuity at nonreal parameters by the reciprocal Gamma and finite product formulas. The result is a scalar identity. It leaves the radial integration, compact action and identification of a root measure separate.
