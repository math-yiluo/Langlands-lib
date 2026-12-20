# From compact-test kernels to the full Hermitian phase identity

`planeKernelWeight` is the periodized kernel evaluated at the Hermitian
level row, the weight used inside `planeKernelIntegral`. A continuous
compactly supported kernel gives a continuous periodization on a compact
quotient. Pulling it back gives a bounded measurable weight, so multiplication
by it preserves integrability for `planeHaar`.

Assume the diagonal block is nonempty, its coefficients are symmetric units,
and the finite dimensional simple rational algebra is a division algebra with
involution of the second kind. For a Wigner test with nonnegative real part,
`hasKernelBound_planeKernelWeight` bounds that real part times the norm of
the weight by an integrable function with convergent integrals along the
approximation. Indeed the periodized absolute kernel dominates the norm of
the periodization. By `IsLevelApproximation.abs`, this new kernel is still
an approximation. Its integrals against the test converge by
`summable_planePhaseIntegral_wigner` and `tendsto_planeKernelIntegral`.

`IsPlaneKernelLimit.integral_eq_phase` extends the geometric limit on
compactly supported continuous tests to a phase formula on all Wigner tests.
The proof adapts the cutoff argument in `HermitianKernelIdentity`. Here
`HasTestDecay.planeBox` gives a Schwartz bound on a compact open subgroup.
Apply `exists_schwartz_envelope` to absorb an extra factor of $1+\|x\|$.
Cutting this envelope off on the same subgroup gives another Wigner test,
so the preceding kernel bound applies directly. Temperate growth from
`IsPlaneKernelLimit.hasTemperateGrowth` makes both tests integrable for the
limit measure. Outside sufficiently large compact sets the original test
is bounded in norm by any given positive multiple of the real part of the
envelope. Thus `integral_eq_of_kernel_limit` applies. When the multiplier is
the real mass of the ambient quotient, `IsPlaneKernelLimit.isPlanePhaseMeasure`
expresses the resulting identity in the form used by the mass comparison.
