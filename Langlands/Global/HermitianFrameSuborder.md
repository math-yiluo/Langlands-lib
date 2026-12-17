# Equal multiplier images for suborders

`IsFrameSuborder τ Λ Γ` means that Γ is a full τ-stable order inside Λ and
that each x in Γ satisfies x + τ(x) ∈ 2Λ. The split order of a weighted
frame lattice has this property when the lattice is even, the level is
positive and the level clears the denominator of the inverse coefficient.
Indeed, the half skew difference lies in the weighted lattice by
`IsEvenFrameLattice.skew_part_mem`. Subtract it from x to obtain the half
symmetric sum in Λ. Continuity and closedness of twice the completed order
extend this condition to the finite adeles.

`IsFrameSuborder.multiplier_eq` considers a simple finite dimensional rational
algebra with a second-kind involution σ stabilizing Λ and the adjoint τ for
a symmetric unit. Take a suborder as above for each of τ and σ. Their
principal congruence subgroups have identical multiplier images at every
positive level divisible by a fixed positive integer.

The complementary projectors for growing finite sets of places tend to zero
coordinatewise in the integral product, hence in the finite adeles. By the
tube lemma applied to scalar multiplication on the compact completed Λ,
projection away from a sufficiently large finite set takes this whole order
into either open completed suborder. Enlarge the set to use
`exists_integralFrameFactor`. Conjugation by the factor and its inverse
preserve the completed Λ and intertwine the involutions off this set.
`frameMultiplierLevel_subset` applies in both directions with the same
modulus, twice the product of the selected primes.
