# Orbital masses from a compact-test kernel limit

`IsFrameTestOrbit` collects the analytic hypotheses on the family of tests in the Hermitian orbit comparison. These comprise local domination by Schwartz functions on finite lattice boxes, continuity in the frame coordinates, the prescribed dilated and modulated box tests, and transformation laws up to unit phases.

`masses_eq_of_frameKernelLimit` proves that the weights at the given unit level and at zero both equal the positive comparison constant. It assumes the division algebra condition, the geometric support, finiteness and unfolding hypotheses of `masses_eq_of_hermitianOrbit`, the orbit and reduction hypotheses, and a compact-test kernel limit for the constant-weight measure scaled on the kernel side by the total mass of the parameter measure.

The Fourier transformation law transfers box bounds and continuity to the Fourier transforms of all orbit tests. At dilation one and modulation zero this gives `IsFrameFourierBox` on the initial lattice. The kernel limit gives temperate growth on each projected box by `IsFrameKernelLimit.hasTemperateGrowth` and the phase identity on every orbit test by `IsFrameKernelLimit.integral_eq_phase_of_box`. Substitution into the Hermitian orbit comparison yields the two equalities.
