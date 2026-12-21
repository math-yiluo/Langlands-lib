# The Weyl intertwiner under a scalar integrability condition

`WeylLift.integralOperator` constructs the unnormalized operator of AGIKMS, arXiv:2410.13504v3, §1.7, pp. 24–25, in the smooth model of `ArchimedeanWeyl`. The construction works for any unitary Hilbert representation $\sigma$ of the source zero Levi. In the convention $F(g)=f(g^{-1})$, it gives

$$
(JF)(g)=\int_{(N_Q\cap wN_Pw^{-1})\backslash N_Q} F(gu^{-1}w)\,d\mu([u]).
$$

Here $w$ denotes the chosen representative of a `WeylLift P Q`. The identity representative gives the same-Levi formula whenever the lift identifies the Levi factors by the identity. `realizes_integralOperator` gives Bochner integrability and this equality for every smooth section and every $g$. `unique_realizes` gives uniqueness by evaluation.

## Hypotheses on the quotient

The measure is Borel. `MeasureLaw` requires right $N_Q$-invariance and a measurable conjugation map $[u]\mapsto[lul^{-1}]$ for $l=m\exp X$ in the target Levi. Its pushforward must be

$$
\exp\big(\rho_P(w^{-1}X)-\rho_Q(X)\big)\,\mu,
$$

where $w^{-1}X$ denotes `w.split X`. These are exactly the changes of variables used below. There is no choice of overall scalar normalization in the construction. The other analytic input is integrability of `w.weight ν`, given by

$$
h([u])=H_P(u^{-1}w),\qquad
W_\nu([u])=\exp\big(-\operatorname{Re}\nu(h([u]))-\rho_P(h([u]))\big).
$$

These formulas derive from the section law and the Iwasawa height in `IwasawaHeight`. This module does not establish the measure law, determine a chamber of integrability or continue the family beyond convergence.

## Estimates and smoothness

Right multiplication by a source radical element leaves the height unchanged by `iwasawaHeight_mul_inducing`, since the Levi projection is the identity. This proves that `height` descends. The quotient map is open and continuous, so the height and the section kernel are continuous. The quotient inherits second countability, which gives strong measurability even for Hilbert targets without a separability assumption.

Decompose $u^{-1}w=ks$ with $k$ compact and $s$ in the inducing subgroup. The normalized covariance and unitarity give `norm_kernel_le`, bounding the integrand at $g=1$ by $W_\nu([u])\,\|F|_K\|_\infty$. Consequently `integralAtOne` is a complex linear map bounded by the compact supremum seminorm times $\int W_\nu\,d\mu$. Translation of the input by $g^{-1}$ gives the general integrand at the identity and hence integrability at every $g$.

`integral_eq_translated` identifies the entire output with translated evaluation of this map. In the notation of `CoverInducedSectionTranslatedEvaluation`, the singleton consisting of the empty derivative word suffices for the estimate. `coverTranslatedSectionEvaluation_smooth_bound` gives smoothness. For any operator realizing the integral, `continuous_of_realizes` applies `continuous_coverTranslatedSectionMap` to this same bound. Both topologies are `coverInducedSectionTopology` at the identity cover.

## Target covariance

Right translation of the quotient by $n^{-1}$ absorbs the argument $gn$ for $n\in N_Q$. For $l=m\exp X$ put $v=lul^{-1}$. The identity

$$
glu^{-1}w=gv^{-1}w(w^{-1}lw)
$$

allows source covariance at $w^{-1}lw$. The continuous linear action of $\sigma((w^{-1}mw)^{-1})$ passes through the Bochner integral. The pushforward factor above changes the source exponential $\exp(-\nu(w^{-1}X)-\rho_P(w^{-1}X))$ to $\exp(-\nu(w^{-1}X)-\rho_Q(X))$. This gives precisely the covariance for `w.act σ` and `w.parameter ν`. Finally the kernel commutes with left translation by associativity, giving the intertwining identity.
