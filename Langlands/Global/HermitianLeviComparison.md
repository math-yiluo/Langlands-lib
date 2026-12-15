# Comparison of two masses by rational reduction

`IsLinearFrameUnfolding` adds commutation with right multiplication by
rational units to the isometry and measure identities of `IsFrameUnfolding`.
For a finite dimensional simple rational division algebra with a second
kind involution and invertible distinguished level $a$,
`IsLinearFrameUnfolding.masses_eq` identifies the weights at $a$ and zero
with the real mass of the averaging measure. It assumes a finite averaging
measure, a normalized frame family with Haar chart measures, and a lattice
containing one.

This is an application of `masses_eq_of_frameReduction` to the enlarged
rational group of `HermitianLeviTests`. The unfolding gives support at
the two specified rational vectors. The normalized kernel limit gives
temperate growth and identifies the constant-weight integral with a
multiple of the phase integral series. The theta unfolding then gives
temperate growth for the variable weights. Local box domination and the
Fourier law supply the needed bounds for each test and its transform.

The norm of the discrepancy is invariant under each generator.

* For Fourier transformation, a box test nonzero at zero gives measure
  preservation of the isometries. Lattice Poisson summation and invariance
  of the quadratic phase series give the discrepancy identity. The kernel
  formula at the transformed test follows by cancelling its unit scalar.
* Rational modulation uses the common finite and real rational levels in
  `adelicFrameDiscrepancy_modulation`.
* For a rational diagonal, the unfolding and the kernel formula reduce
  invariance to `integral_puncturedThetaMeasure_levi` and
  `phaseIntegralSeries_levi`.

`IsNormalizedFrameFamily.distinguished_masses_division` applies this result
to the adelic frame unitary group. It assumes finite ambient domain mass,
finite stabilizer volumes at the other levels, and normalized orbit rectangles
at zero and $a$. The rectangular masses both equal the real ambient domain
mass. The proof uses `IsNormalizedFrameFamily.exists_unfolding`, obtains
commutation from `adelicUnitaryAction_levi`, and takes the integral span of
one and a rational basis for the auxiliary lattice.
