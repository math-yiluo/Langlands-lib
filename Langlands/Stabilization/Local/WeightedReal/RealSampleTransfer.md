# Uniform samples from several changes of variables

`RealSampleTransferStatement` is a measure argument for controlling a finite sum of functions on a common quotient $Q$. The parameter $H$ approaches a countably generated filter $L$. A fixed nonzero finite measure $\sigma$ lives on a parameter space $Z$, with varying maps $\psi_H:Z\to Q$. Each real function $f_{i,H}$ has its own parameter space with finite measure $\nu_i$ and maps $\phi_{i,H}$ into $Q$. Assume eventually all maps and functions are measurable and
$$
  (\psi_H)_*\sigma\ \leq\ (\phi_{i,H})_*\nu_i
$$
for every $i$. Also assume for each $i$ that $|f_{i,H}(\phi_{i,H}(a))|$ is eventually bounded in $H$ for almost every $a$ with respect to $\nu_i$, allowing the bound to depend on $a$.

Then the $\sigma$-mass where some $|f_{i,H}(\psi_H(z))|>B$ tends to zero as $H$ approaches $L$ and $B$ tends to infinity independently. For the spatial sample conclusion let $\pi:Z\to V$ be measurable with $\pi_*\sigma\leq\mu$, and $K\subset V$ have finite $\mu$-measure. Suppose eventually for almost every $z$ one has $\pi z\in K$ and a chart point $y$ with $h_y=H$, $x_y=\pi z$ and
$$
  \|p_y\|=\exp\left(r+\sum_i f_{i,H}(\psi_H(z))\right)
$$
for a constant $r$. There are uniform positive lower and finite upper bounds for the norm on samples whose spatial coordinates in $K$ have $\mu$-outer measure at least $\sigma(Z)/2$ for every sufficiently close parameter. No measurability of the choice of $y$ is needed.

This internal criterion is motivated by the adjacent parabolic comparison in Arthur, *The local behaviour of weighted orbital integrals*, §4, pp. 240–244, especially (4.1)–(4.3). Each adjacent difference may be tested in an adapted parabolic coordinate system. Dominated convergence for the exceptional sets there, followed by comparison on the common quotient and a finite union bound, gives the samples needed for `RealWallExtensionStatement`. The criterion assumes the indicated pointwise bounds and measure comparisons. It makes no assertion about extension of the coordinate transitions.
