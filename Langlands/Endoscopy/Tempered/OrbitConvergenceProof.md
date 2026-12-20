# Absolute convergence by averaging over a compact quotient

`Langlands.Endoscopy.Tempered.orbitConvergence` proves `OrbitConvergenceStatement` by adapting the averaging argument of `Langlands.HarmonicAnalysis.UnitConjugation.CocompactOrbitalMeasure` to arbitrary continuous actions under the stated hypotheses. This gives a criterion for the orbital distributions appearing in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3).

## Averaging the measure

Choose a continuous nonnegative function $\rho$ on $G$ whose integral along each $Pg$ is one, that is, $\int_P\rho(pg)\,d_rp=1$ for right Haar measure $d_rp$ on $P$. The construction in `QuotientNormalizingFunction` controls the support above a compact set of representatives. Compactness of $P\backslash G$ therefore puts the support in a compact set $C$. The measure $m=\rho\,dg$ is nonzero by continuity and the normalization.

Let $M$ be the image of $m\times\sigma$ under $(g,y)\mapsto g^{-1}y$. For a nonnegative measurable function $f$ on $X$, set

$$
\varphi(g)=\int_X f(g^{-1}y)\,d\sigma(y).
$$

Then $\varphi(pg)=\Delta_P(p)\varphi(g)$ by the assumed law of $\sigma$. Replacing $f(z)$ by $f(k^{-1}z)$ replaces $\varphi(g)$ by $\varphi(gk)$. By `lintegral_modularEquivariant_mul_right` the two integrals against $m$ agree. Thus $M$ is $G$-invariant. For compact $K\subset X$, the part of the preimage above $C$ lies in $C\times(CK)$. The remaining part is null. This proves finiteness of $M$ on compact sets.

## Comparison on the orbit

The continuous map $e\colon H\backslash G\to X$ given by $Hg\mapsto g^{-1}x$ is injective. On each compact set of a countable compact covering it is a closed embedding. The images of Borel sets are countable unions of Borel images under these restrictions. Thus $e$ is a measurable embedding without requiring any local closedness of the orbit.

Almost every point for $\sigma$ belongs to the orbit, hence $M$ gives zero mass to the complement of the image of $e$. Pulling $M$ back by $e$ gives a nonzero right invariant measure on the quotient, finite on compact sets. Its pushforward is $M$. Compatibility makes the supplied $\nu$ regular, nonzero and right invariant. The pullback is also regular since $H\backslash G$ is locally compact, Hausdorff and second countable. Hence `exists_pos_smul_eq_of_rightInvariant_quotient` gives $\nu=c\,e^*M$ with $c>0$. A Schwartz–Bruhat function is continuous and compactly supported, hence integrable for $M$. This gives absolute convergence for $\nu$, and linearity of the integral gives the required distribution.
