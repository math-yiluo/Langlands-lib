# Temperate growth from kernels on extended Hermitian spaces

`IsPlaneKernelLimit` specifies the geometric input for a measure $\xi$ on the
adelic space of a diagonal Hermitian block with a hyperbolic plane. There is
a family of level approximations shrinking to zero for which, on every
continuous compactly supported test, `planeKernelIntegral` multiplied by a
fixed complex number $m$ tends to the integral against $\xi$. The definition
also requires those tests to be integrable against $\xi$.

The two estimates below extend the translation argument of
`HermitianPhaseGrowth` and `HermitianKernelGrowth` using the plane pairing.
They assume a nonempty diagonal block of symmetric units and a finite
dimensional simple rational division algebra with involution of the second
kind.

* `exists_bound_shiftedPlaneTest` gives absolute convergence of the phase
  series of each translate of a Wigner test, with the norm of the sum bounded
  uniformly in the translation. Translation preserves the original overlap
  integral. By `fourier_shiftedPlaneTest` it only introduces a character on
  the Fourier side, preserving the second overlap integral as well. Inversion
  for the translate follows from the character law and inversion for the
  original test. Thus `hasGraphDecay_planePhaseIntegral` works with the same
  gap and decay constant at every translate. `summable_of_graph_decay` bounds
  the nonzero terms, and Haar invariance fixes the constant term.
* `IsPlaneKernelLimit.hasTemperateGrowth` proves temperate growth of the real
  projection after restriction to an arbitrary compact finite set. Use a
  compactly supported Schwartz function whose real part is nonnegative and
  at least one on the unit ball, cut off on a compact open subgroup at the
  finite places. On each translate the assumed limit and
  `tendsto_planeKernelIntegral` identify its integral with the scaled phase
  series. The uniform bound gives the hypothesis of
  `temperateGrowth_of_box_translates`, which uses a finite cover at the
  finite places to bound the mass of every real unit ball.
