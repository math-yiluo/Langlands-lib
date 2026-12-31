# One local character on a joint height fibre

In the ordinary character comparison for Arthur, *A stable trace formula I*, §6, pp. 88–89, (6.6), the level condition of §3, pp. 38–39, allows a single local height-kernel coordinate to vary. This module relates `TensorDensity` to `SliceOperators` on exactly these slices.

Fix a point $g$ of the level domain, a place $v$, and coordinates $y$ in the product of the individual height kernels. `vary` replaces $y_v$ by $z$ and then translates by $g$. This is a closed embedding. The $v$-coordinate of the resulting point is `argument`, namely $g_vz$. For a continuous compactly supported kernel $a$, `atPlace` acts by integrating
\[
 a(g\,y[v\gets z])\,\tau_v(g_vz)
\]
against the chosen local Haar measure on the kernel at $v$.

Take $a=(f*b)*f^*$ with $f$ a realized outer kernel. For an element $d$ of the local compact group, the conjugate $g_v^{-1}dg_v$ lies in the local height kernel since $d$ has zero height. Left translation by this conjugate multiplies the argument by $d$ on the left and multiplies the level point by the single-place inclusion of $d$ on the left. Thus `KernelRank.slice_image` gives `atPlace_mem` in precisely the space `LevelTensor.image` used for the tensor calculation.

Under compact admissibility of the local models, `atPlace_trace` applies `KernelRank.slice_trace` with this finite-dimensional space. It proves that the operator is trace class and that its trace is the integral of the restricted kernel against `LevelTensor.factor` at $g_vz$. The same factor works for every choice of $g$, $y$ and $b$. The local computation requires no realization of the local models as factors of a global representation.
