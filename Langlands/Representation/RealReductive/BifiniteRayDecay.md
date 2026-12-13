# Decay on a standard face

`BifiniteInduction.ray_decay` assumes the coefficient asymptotics statement.
For an enveloping-centre-finite, bifinite function in every $L^p$ for $p>2$
on the zero group, taken to be the whole group of inner type, it gives
$$
 e^{(\rho_P-\eta)(tH)}f(\exp(tH)m)\longrightarrow 0
$$
for the regular element $H$ of a standard face $P$, $m$ in its zero Levi
and $\operatorname{Re}\eta(H)>0$.

The argument adapts `TemperedCoefficientLeadingExponents`. The split centre
is trivial by the split product decomposition. Some positive root of the
minimal parabolic is positive on the included ray. Otherwise the direction
lies in the Lie algebra of the split centre, hence vanishes, contradicting
strict positivity of the real part. Apply the integrability criterion as
$p$ decreases to two. Every chamber exponent is dominated by a leading
one, so has nonpositive real part on the ray. Regrouping transfers this
inequality to the face. `faceRayPolynomialGrowth` bounds the coefficient
normalized by $e^{\rho_P(tH)}$ by a polynomial. The additional exponential
dominates this polynomial, as in `ChamberGrowthNecessity`.

This is the decay estimate used to compare with the leading term of
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups* (2000), IV.4.4(1), printed p. 84.
