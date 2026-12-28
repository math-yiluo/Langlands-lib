# Discrete traces at one imaginary radius

Arthur, *A stable trace formula I*, §3, (3.5) and the following paragraph, pp. 39–40, indexes the discrete terms by the norm of the imaginary part of the archimedean infinitesimal character. `FixedRadius` implements this grouping on the adelic spectra of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.3–4, pp. 1207–1213. For an application to Arthur one must use the corresponding normalization of `N.imaginarySize` on the chosen adelic realization, with compatible treatment of central parameters. The calculation works for the general twist in the adelic definitions.

For coefficients $a_i$ and labels $\nu_i$ let $r(\nu)=N.\mathrm{imaginarySize}(\nu)$. `project` multiplies $a_i$ by the indicator of $r(\nu_i)=t$. `part_project` retains the entire coefficient vector of any pair $(\nu,c^V)$ with $r(\nu)=t$. `trace S N t a` is
[`HeckeRegroup.piece S N a t`](../../Global/HeckeRegroup.md). Its value at $f$ is

$$
\sum_{\nu\, :\,r(\nu)=t}\operatorname{tr}_{\nu}(a,f).
$$

The inner trace has exactly the order of summation of `AdelicSpectrum.traceAt`. By expanding the two indicators one gets `traceAt_project`, and hence `trace_project` by the subtype sum formula. In `semiFinite` all support restrictions pass to subsets, while absolute convergence over $\nu$ passes to the indicator of the fibre. `sum_trace` regroups this absolutely convergent family over the real radii to recover the original trace. It never requires absolute convergence of a flattened series over all irreducibles.

`determines` applies `adelicTraceDetermination` to the two projected semi-finite families. Assuming `AdmitsPeaks` on the full test space, equality of the radius traces on all tests with outside units at every sufficiently large finite level is equivalent to $a_i=b_i$ for every $i$ on that radius. The equality hypothesis concerns only the selected $t$. Existence of separating multipliers and semi-finiteness of the initial discrete families remain inputs.
