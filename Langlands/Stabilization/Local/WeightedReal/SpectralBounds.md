# Uniform bounds for a spectral family of distributions

`SpectralBoundsStatement` separates a functional analytic step in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I,
V.1.2, pp. 470–472, especially the continuous seminorm in (2) on p. 470.
It applies before the convolution with the transform of the height cutoff.
It is a derived assertion about distributions, independent of the method
used to estimate individual tests.

Let $T$ be the complex space of compact smooth tests on a Hausdorff smooth
manifold modeled on a finite-dimensional real normed space. Give it
`testTopology`, the locally convex topology defined by extension from
charts. Then $T$ is barrelled for complex seminorms, meaning that every
lower semicontinuous complex seminorm is continuous.

Let $A$ be a finite-dimensional real inner product space with its volume
measure. For an arbitrary index set and a nonnegative size $m(\tau)$,
consider continuous complex linear forms $J_{\tau,v}$ on $T$ indexed by
$\tau$ and $v\in A$, with $F_{\tau,f}(v)=J_{\tau,v}(f)$ continuous in $v$.
Suppose for each test $f$ and natural number $N$ the quantities
\[
 |F_{\tau,f}(v)|(1+m(\tau))^N(1+\|v\|)^N
\]
are bounded jointly in $\tau,v$. There is a continuous complex seminorm
$\alpha_N$ on $T$ bounding these quantities by $\alpha_N(f)$. In
particular the rapid decay assumed test by test still has to be proved
for a given spectral family.

Every $F_{\tau,f}$ is integrable. For each $N$ another continuous complex
seminorm $\beta_N$ simultaneously bounds
\[
 (1+m(\tau))^N\int_A|F_{\tau,f}(v)|\,dv,\qquad
 (1+m(\tau))^N\left|\int_A e^{-2\pi i\langle v,X\rangle}F_{\tau,f}(v)\,dv\right|
\]
by $\beta_N(f)$ for all $\tau,f,X$. Each height coefficient at fixed
$\tau,X$ is continuous in $f$. These conclusions use the strict inequality
between a chosen decay exponent and the dimension of $A$.
