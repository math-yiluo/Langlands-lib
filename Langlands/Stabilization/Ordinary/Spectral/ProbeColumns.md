# Local trace limits and the row on a height fibre

The application is the ordinary character comparison for Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89. The compound expansion (6.6) on p. 89 reads
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
 \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The argument here concerns identification of a finite unitary row. It assumes the matching of probes described below. It neither constructs such probes for endoscopic transfer nor proves (6.6).

## Comparison for one test

Use the level domain with central character fixed as in `LevelCharacter`. For a realized level kernel $k_i$, let $f=(k_i*b)*k_i^*$ with both convolutions taken using `m.dg`. The middle kernel $b$ is any compactly supported continuous function on that domain. Fix $g$ in the domain. Put $t(y)=f(gy)$ on the product of the local height kernels and use the product of the given Haar measures $dy_v$. The central projection, when forming the inducing tensor below, uses `m.dz` and the level character as in `LevelKernel.test`. The fibre integrands use the full convolution before projection.

For a local model $\sigma_v$, `Tests` requires that the moments
\[
 \int t(y[v\gets z])\,u_{v,n}(z)\,dy_v(z)
\]
converge for every $y$ to the trace of `atPlace`, the integral of the local action at $g_v z$ against the same slice of $t$ and measure $dy_v$. The moments must be bounded uniformly in $n,y$ for this place, model, $g$ and $f$.

In `evaluate_eq` fix an orbital tensor $q$, an identification $e$ of its slots with the places, local forms $a_w$ and a finite row $(d_r,\pi_r)$. Each $\pi_r$ has a `LevelTensor` realization with local models $\tau_{r,v}$ satisfying `LevelTensor.Admissible` for the chosen compact subgroups. The hypotheses on the probes, also packaged in `Probed`, are `Tests` for every $r,v$, pointwise convergence $l_{w,n}\to a_w$, and the identity
\[
 \operatorname{evaluate}((l_{w,n(e(w))})_w,q)
 =\sum_r d_r\int t(y)\prod_v u_{r,v,n(v)}(y_v)\,d(\otimes_v dy_v)(y)
\]
for every independent choice of indices $n$. By `atPlace_trace` the limiting trace is the moment with continuous weight $z\mapsto\operatorname{factor}_{r,i,v}(g_v z)$. Thus `SliceLimits.compare` replaces all the probes by these limiting forms and weights. By `fibre_factor` the resulting integral for entry $r$ is `fibreTrace` of $\pi_r$ on $f$ at $g$. This proves equality of the target evaluation and the sum of fibre traces with coefficients $d_r$.

## Application to height cuts

`RowModels` fixes the tensor realizations and compact admissibility just on the support of a finitely supported row. `RowModels.compares` specializes `Probed` to those entries. `RowModels.row` reindexes the resulting sum over the support, allowing an empty row.

For a label tuple $a$ and row $d$, `TestedColumn` requires one such family of models. For every outer index and middle index of `FullColumn`, the comparison must hold for almost every height $x$ with $g=s(x)$, orbital tensor `inducingTensor` of the projected test, and forms `columnForms` given by the local traces at the labels composed with the cuts at $x$. The probes may depend on the indices and $x$. Applying the support formula at these heights gives `full_of_tested`.

Finally `identify_tested` uses `identify_full` with the quotient measure from `slicing`, a measurable right inverse to the height label, the specified `LevelModel`, `HeightCuts` and the local support hypotheses. If each tuple with nonzero product entry has a tested row $d_a$, the branch coefficient `delta` equals $\sum_a \operatorname{productEntry}(j,a)\,d_a$. No comparison is needed for the other tuples.
