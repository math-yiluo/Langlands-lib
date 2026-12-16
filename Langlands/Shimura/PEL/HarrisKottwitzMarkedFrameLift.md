# Prime-local lift of a comparison between equal frames

Suppose two fixed points have markings into a common rational virtual
object with the same pair of frames, using the Dieudonné realization of a
finite source with coherent duality. `MarkedFrame.primeLocalIso` identifies
the underlying abelian varieties in the prime-local category. By
`primeLocalIso_hom`, its rationalization is the first marking followed by
the inverse of the second.

The proof of `integral_of_tests` uses `VirtualTwist.exists_periodBasis`
on the source. The equality `traitCMTriple_period` identifies its period
with the degree of the test field. Thus `CrystalFrame.integral_of_inverse_tests`
applies to the inverse marking.

For `exists_homP`, take a vector in the integral crystal of the second
point. To prove that its pullback along the rational comparison is integral,
test against every period covector integral on the first marked crystal.
The two `lattice` conditions put that covector in the same shifted period
lattice, so it is also integral on the second marked crystal. Composing
the pullbacks cancels the first marking, giving the desired integral
value. `lift_of_pull_integral` then lifts the rational homomorphism to the
prime-local category by Dieudonné realization and reflection for the
$p$-divisible group.

Exchanging the points lifts the inverse as well. Faithfulness of
rationalization on prime-local homomorphisms gives the inverse identities
in `exists_primeToPIso`. The isomorphism here concerns the underlying
abelian varieties. Compatibility with the tuple structures is a separate
condition.
