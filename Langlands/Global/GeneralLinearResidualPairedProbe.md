# The paired concentration test

`pairedProbe` is the product of the powered height concentration test at
$z$ and the conjugate of the same powered test at
$(-\overline z)\circ\tau$. Its scale and subdivision index are the two
components of $a$. `conj_gramTest_planeEntry` expresses the conjugate of a
quadratic Gram test exactly as the integral of the original kernel times
`weylHeightTest` at $(0,u)$ times `pairedProbe`. This keeps the phase for
regrouping. The proof expands the two finite sums as in
`gramTest_planeEntry_le` and uses `concentrationCoeffs_eq` on each.

On the moving planes of real parts $(1+T^{-1})\Re s$, suppose $\Im s$ is
represented by an imaginary centre and the source and target tilts are
uniformly bounded above. Let the integrable kernels have scaled growth
$T^q(1+\|z\|)^N$ and local order $m$ in the sense of `HasLocalPlaneBound`
when $(-\overline s)\circ\tau=s$. If $\max(q-m,0)<k-1$, where $k$ is the
number of intervals, `tendsto_pairedProbe` proves vanishing of the integrals
against `pairedProbe` of power $k+N+m$ in the successive limits of the
subdivision index and then the scale.

At each fixed scale dominated convergence replaces the two finite averages
by the divided difference of the exponential. The tilt bounds give an
integrable majorant proportional to the absolute kernel. Apply
`heightConcentration_decay` to both limiting factors. Reserve $m$ powers of
both decay denominators for `pairedKernel` and keep the other $k+N$ powers
of the source denominator. The resulting bound is a fixed multiple of the
concentration mass of the divided kernel. `HasScaledPlaneGrowth.paired`
and `tendsto_concentrationMass` make this tend to zero.
