# The filtered comparison and the Harris polarized lifting property

The theorem proves the implication from underlying abelian-scheme lifting and
the filtered de Rham comparison to the exact level-free Harris lifting
statement. The morphism to the spectrum of the CM field supplies a rational
algebra structure on the thicker ring. The central simple algebra is finite
and simple over the rationals, so a finite rational basis gives the integral
lifting equations used in the polarized assembly.

Choose an underlying abelian-scheme lift along the original surjection. The
spectrum of the quotient by its kernel is isomorphic to the original reduced
base. Pull the original positive polarized action along this isomorphism and
transport it by the reference marking to the actual quotient abelian scheme.
The original integral polarization and integral multiples of the action basis
then have simultaneous lifts from the filtered cohomology argument on an
inversion-compatible cover. Transport their equations back along the
isomorphism of reduced bases. The polarized assembly reflects positivity,
recovers the action, and gives the multiplier-one equation on every specified
dual evaluation.

This is the rational characteristic-zero assembly of the Hodge lifting
argument of Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
14 March 2021 revision, §§2.2.2 and 2.2.4. The filtered comparison and the
underlying reference lift are hypotheses of this implication.

`divisionCMPolarizedActionArtinianLifting_of_poincareTensor` derives the
filtered comparison from the Poincaré tensor and uses
`abelianArtinianLifting` for the underlying reference lift.

The polarized action over a surjective base change is `PolarizedWeilLevel.polarizedPullbackSurjective`. [Polarized pullback and constant reference](PolarizedWeilConstantReference.md)
