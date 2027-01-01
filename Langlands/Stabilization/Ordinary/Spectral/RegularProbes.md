# Continuous approximation on the regular locus

The intended application is an ordinary character calculation for Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89. In (6.6), p. 89, the expansion is
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
 \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
This auxiliary result supplies the analytic approximation in `SliceLimits.Tests` under a local character density hypothesis. It does not establish that hypothesis or the endoscopic expansion.

A `RegularDensity` on a parameter space $Z$ consists of a continuous real function $d$ and a complex function $\Theta$ continuous on $\{d>0\}$. The probe of index $n$ is
\[
 \Theta_n(z)=\min(1,\max(0,n d(z)-1))\,\Theta(z).
\]
For each fixed $n$ this is continuous, since the multiplier is zero near every point where $d\le 0$. The norm is bounded by $|\Theta|$ everywhere, and at each regular point the probe eventually equals $\Theta$.

For a continuous $p:Y\to Z$ and measure $\mu$ on $Y$, `Good` asks that $\Theta\circ p$ be locally integrable and $d(p(y))>0$ almost everywhere for $\mu$. Suppose $Y$ is Hausdorff with its Borel measurable space. Let $t_x$ be continuous tests on $Y$ with a common bound $B$ on their norms and support in a fixed compact $K$. Then `moments` gives
\[
 \int t_x(y)\Theta_n(p(y))\,d\mu(y)\longrightarrow
 \int t_x(y)\Theta(p(y))\,d\mu(y)
\]
for each $x$, with the norms of the left sides bounded uniformly in $x,n$. Both claims follow from the integrable majorant $1_K B |\Theta\circ p|$. The single compactly supported test case is `tendsto_test`.

In `tests`, $Y$ is the local height kernel at $v$, with its given Haar measure $dy_v$. For $g$ in the level domain and a compactly supported continuous function $f$ there, the tests are $t_y(z)=f(g\,y[v\gets z])$. The restriction $y\mapsto f(gy)$ has compact support by the closed embedding in `LocalHeightProduct`. Projecting that support onto $Y$ gives a common compact set for the slices. The theorem assumes `Good` on $Y$ and that the integral against $\Theta\circ p$ equals the trace of `atPlace` on each slice, with local action at $g_vz$ and the same measure $dy_v$. The estimates then give `Tests` for the continuous weights $\Theta_n\circ p$. There is no inference of regularity on a fibre from regularity almost everywhere on the ambient group.
