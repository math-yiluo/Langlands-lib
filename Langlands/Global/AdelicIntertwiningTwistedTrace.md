# Translated intertwining expansions

Suppose a section is the product of a section $\varphi_0$ and the source height
power with parameter $iy$. For a finite expansion of the ordinary intertwining
operator on $\varphi_0$ with vectors $\psi_j$ and coefficients $b_j$,
`translatedIntertwiningExpansion` is the function
\[
  (z,g)\longmapsto \sum_j b_j(zv+iy)\psi_j(g).
\]
The translation accommodates the imaginary twist in the description of cuspidal
pair sections by square-integrable inducing forms.

`translatedIntertwiningExpansion_trace` assumes the coefficients are meromorphic
in coordinates with common holomorphy domain $D$ and the expansion holds for
sufficiently regular parameters. For a transverse, eventually regular line and
at points $g$ where all target height powers are one, this expression agrees with
the ordinary intertwining evaluation on the twisted section on a common right
half-plane. It also gives the analytic values of that continuation on any set
where $zv+iy\in D$. Indeed, adding $iy$ preserves regularity, the two target
height factors are trivial, and multiplication of source height powers gives
the same integrand. Translation preserves meromorphy in coordinates, so
`intertwiningOperator_lineTrace` applies. An empty expansion is treated as the
zero function on the full parameter space.

`HasMeromorphicLineTrace.of_separating` transfers such a trace from separating
evaluations to any linear functional on a finite-dimensional space. It writes
the functional as a finite linear combination and takes the corresponding sum
of the meromorphic continuations. `HasMeromorphicLineTrace.integral` uses this
on the span of the vectors of a finite expansion. Integrability of each vector
against the weight makes integration a linear functional there, and point
evaluations separate this span. The coefficients need no individual continuation
on the line for this integration argument.
