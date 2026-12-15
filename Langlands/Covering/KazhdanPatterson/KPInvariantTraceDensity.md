# An invariant density for matched linear traces

`kpInvariantTraceDensity` proves `KPInvariantTraceDensityStatement`, a refinement of the integral formula in `KPMatchedTraceDensity` that keeps pointwise information. Over a characteristic-zero nonarchimedean local field, let $p$ denote projection from the determinant-twisted cover with local splitting data. Fix the faithful coefficient character, an upstairs Haar measure $\nu$, and an irreducible square-integrable linear representation $\pi$ of rank $r$. Give the linear group the Haar measure $\mu=p_*\nu$.

There is a measurable conjugation-invariant locally integrable function $\theta$ on the cover, zero away from regular semisimple projections, such that every `PowerTransfer.AveragedMatch` pair $(f,\tilde f)$ satisfies

$$
\int \tilde f(g)\theta(g)\,d\nu(g)=|n|_F^r\operatorname{tr}\pi_\mu(f).
$$

On regular semisimple projections, $\Delta(p(g))\,|\theta(g)|$ is bounded by a single nonnegative constant. Here $\Delta$ is `kpWeylDiscriminantFactor`. There is a choice $b$ of the ordinary character values on the regular semisimple locus such that, for each such $g$, there are coefficients of absolute value one giving

$$
\Delta(p(g))\theta(g)=\sum_{t^n=p(g)} \Delta(t)b(t)w_g(t).
$$

The formal statement uses `finsum`. The coefficients may depend on $g$.

The proof uses `kpLocalSheetMeasure` for an auxiliary linear measure and `kpRegularStarDensity` for the scaled dual star pullback. Local values give continuity on the open regular locus. Extension by zero yields a measurable representative, locally integrable by `kpLocallyIntegrable_of_regular_bound`. The nonpower formula and the local computation `kpRegularStarLocalValue` identify the density at nonpowers and at star images. The scalar $|n|_F^r$ cancels the power-map denominator. Translation by a kernel element multiplies the value by the coefficient character. Thus `kpStarDensityCovariance` gives conjugation invariance on the regular locus, and translating from any chosen root gives the displayed formula with unit coefficients by finiteness of the kernel. At nonpowers the sum vanishes. Finally `PowerTransfer.integral_transfer` and the ordinary character integral formula give the matched trace identity for the pushforward measure.
