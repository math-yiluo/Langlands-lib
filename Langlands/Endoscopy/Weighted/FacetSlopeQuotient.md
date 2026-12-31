# Geometric Lie quotients and slope projections

For the filtration `Chart.splitBound` over the separable closure, `Layer C v d` is the additive quotient of vectors of depth at least $d$ by those of some strictly larger rational depth. This construction uses the bounds in `FacetBase` and their additivity in `FacetFixesRationalProof`. It allows arbitrary rational root values at the position $v$.

The slope toward $p$ of a root coordinate $a$ is $p(a)-v(a)$, and the toral slope is zero. The operation `mask` retains an arbitrary set of coordinates. It preserves every bound and so descends to each quotient. Masks compose by intersection. Summing over the fibers of a labeling gives the identity. With slopes as labels this gives the `Slices` structure of `FacetSlopeAction`.

A vector of depth at least $d$ supported on slope $s$ has depth at least $d+s$ at $p$. If $g$ fixes both $v$ and $p$, its adjoint action preserves both bounds. Projecting the result onto slope $r<s$ gives depth at least $d+s-r$ at $v$, hence zero in the quotient. The same holds for the inverse. Thus each such $g$ acts triangularly on every `Layer`.
