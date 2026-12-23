# Summing the virtual traces before Fourier integration

`RadiusInterchangeStatement` gives a Fourier integral for the fixed-radius distribution of `NormalizedDiscrete`. It uses the normalization of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. The uniform convergence assertion is a derived estimate. The distribution in `atRadius` is defined as a sum of individual coefficients at zero.

Fix a proper family with its geometric and operator inputs and finite index types. Assume counted discrete spectra for the untwisted canonical action and the underlying right actions of the source parabolics. Assume the level outside $V$ is preserved by $\theta$ and $\omega$ is trivial there. Choose an archimedean Cartan frame for the radius. For any compact adelic test $f$, let $T_j(p)$ denote the trace of the full virtual operator `piDisc` at frequency $p$ and label $j$. This includes the proper coefficients and the central normalization. The proper terms use `R.terms` with any initial label, with selection at $j$ made by `piDisc`.

There is a summable real majorant, independent of $p$, for $|T_j(p)|$ over the image of all pairs of infinitesimal and away Hecke characters. The central generators $z(x)$ are the enveloping algebra images of the derivatives of the fixed height lift. At radius $t$ take the pairs satisfying `IsInvariantLabel`, $\nu(z(x))=0$ for all $x$, and $\|\operatorname{Im}\nu\|=t$ in the chosen frame. Write
$$
T_t(p)=\sum_{(\nu,c^V)} T_{j(\nu,c^V)}(p)
$$
for the sum over these pairs. It converges absolutely at every frequency and uniformly as the finite subsets increase. The sum is integrable, and its integral is `atRadius` on the original full label set. At every height $X$ one has the absolutely convergent formula
$$
\sum_{(\nu,c^V)} I_\nu(c^V,X,f)=\int e^{2\pi i\langle X,p\rangle}T_t(p)\,dp.
$$

The analytic ingredients are the proofs `CountedDiscreteSpectrum.rows` and `traceable_and_labelTraceBound` in `CountedDiscreteSpectrum` and the comparison `EllipticRows.comparison` in `EllipticRows`. These use the assumed counted spectra. The common majorant makes it possible to restrict to countable support before applying `SelectedFourier.exchange`.
