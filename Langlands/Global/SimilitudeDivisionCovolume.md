# Similitude covolumes over rational division algebras

`AreTraceCompatible.covolume_eq_of_division` proves the division algebra case
of `UnitarySimilitudeInnerTwistCovolumeStatement`. The additional hypothesis
is that every nonzero element of the algebra is a unit. The statement allows
any symmetric unit $u$, a second-kind involution $\sigma$, trace-compatible
Haar measures on the original and twisted slices, and quotient measures
compatible with rational counting measure.

The argument combines the Weil factorization for the multiplier with the
comparison of adelic line masses. For a symmetric unit $u$,
`frameUnitLevel` is its image in the rational symmetric subspace. The two
levels used are $u$ and $1$, with adjoint involutions the twist and $\sigma$
respectively.

* Choose a rational basis and a Haar measure on the common multiplier group.
  `sliceMultiplier_covolume_factorizations` writes each covolume as the mass
  of the corresponding kernel quotient times the same multiplier quotient
  mass.
* `IsFrameAdjoint.exists_kernelLineMass` applies
  `exists_frameLineFactorization` and `kernel_quotient_mass` to express the
  kernel quotient mass as a line domain mass. The two multiplier maps share
  the same coordinates, so the finite line measures obey the congruence
  identities with the same function `frameMultiplierMass`.
* The real densities have a common scale and the finite congruence trace
  volumes agree at sufficiently divisible levels at the specified stable
  order. Thus `HasFrameLineFactorization.line_mass_eq` compares the two line
  masses. Multiplication by the common multiplier quotient mass gives the
  claimed equality, with no finiteness or positivity required of this factor.
