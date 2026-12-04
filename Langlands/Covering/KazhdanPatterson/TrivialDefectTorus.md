# The diagonal subgroup of a cover with trivial coroot defects

Let `σ` be a central cocycle on `SL_{r+1}(F)` with coefficients in a
commutative group `A` killed by an exponent `n` that is nonzero in `F`. The
hypothesis `hdefect` says that every power coroot defect
`rootCorootPowerDefect` is trivial.

Trivial multiplicative defects make the power lift of each coroot a
homomorphism, `corootHomOfTrivialDefects`. The coroot symbol relations
`powerCorootSymbolRelations` express the commutators of simple coroot lifts
through those defects. Consequently the simple lifts commute and their
product defines the homomorphism `splitTorusOfTrivialDefects` on the diagonal
subgroup `slDiagonalTorus r F`. On each simple coroot its projection is that
coroot (`projection_splitTorusOfTrivialDefects`), so it is a section.

An ascending coroot lift is a product of simple coroot lifts by
concatenation (`rootCorootPowerLift_concat`). In rank at least two,
concatenation through a third index also realizes the reverse coroot lift as
the inverse of the ascending one with the same parameter. Hence
`rootCorootPowerLift_mem_splitTorus`: every coroot lift lies in the image of
the diagonal section. Finally, monomial conjugation takes a coroot lift to a
product of two coroot lifts, one inverted, so
`monomial_conj_mem_splitTorus` shows that conjugation by a lift of a monomial
matrix preserves the image of the diagonal section.
