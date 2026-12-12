# The compact Hermitian pairing on a finite central cover

`ParabolicPair.coverCompactHermitianPairing` integrates the pointwise Hermitian
inner product on the lifted maximal compact. For a finite central cover of an
inner-type real reductive group, `coverCompactHermitianPairing_translate`
proves invariance under simultaneous left translation of continuous sections
of normalized induction at the exponents \(\xi\) and \(-\bar\xi\). Both
sections use the same unitary inducing representation of the covering Levi.
The result holds for every parabolic pair.

The lifted parabolic factorization expresses each parabolic element as a
product of a Levi element, a split exponential, and a nilradical element. The
unitary Levi factors preserve the inner product. The conjugate exponents
cancel and the two half-sums of roots give the inverse modular covariance.
`integral_coverCompact_mul_left_of_inducing` descends a continuous scalar
function with this covariance along the covering projection. Elements in
the kernel have zero split coordinate, so the scalar function is constant on
fibers. The projection is a quotient map and pushes compact probability Haar
measure to compact probability Haar measure. This reduces the invariance to
`ParabolicPair.integral_compact_mul_left_of_inducing` on the base group.

The linear-group pairing is the Hermitian form of the normalized induction
duality pairing. [Wallach, *Real Reductive Groups I*, Lemma 5.2.4](https://doi.org/10.1016/C2013-0-10714-2)
