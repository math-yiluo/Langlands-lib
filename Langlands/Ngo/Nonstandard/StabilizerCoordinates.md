# Rational centralizers in two sets of coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.2.2–5,
computes a local mass using the volume of the integral points of a smooth
model of the centralizer with connected fibres. The discussion of orbits
in §1.5.1 uses geometric conjugacy, while the calculation with the local
Picard group uses Frobenius. This module gives the change of coordinates
needed to use a measure on the original centralizer in that calculation.

Write `F` for the Galois-fixed subgroup of `B`, `Q` for a subgroup of
`G`, and `R` for the rational centralizer. Suppose the multiplicative
homeomorphism `E` from `F` to `Q` carries the condition of fixing `x`
to that of fixing `y`. Given an identification `e₀` of `R` with the
stabilizer in `F`, `stabilizerCoordinates` composes `e₀` with the
restriction of `E`. Its value at `a` has underlying element `E (e₀ a)`.

Suppose `κ` maps the stabilizer in `Q` to the geometric stabilizer and
has underlying map `E.symm`, as in the conclusion of
`Counting.InertiaTransportStatement`. Then `stabilizerCoordinates_comp`
identifies the composite through `κ` with the original inclusion via
`e₀`. This follows by cancellation of `E` with its inverse.
`stabilizerCoordinates_conj` substitutes that identity in the conjugation
formula for corresponding transporters. It gives precisely the formula
on `R` used by `stableMass_of_localMass`.

For a multiplicative homeomorphism `e` from `R` to `T` and a homomorphism
`φ` out of `T`, `kernelAt_of_mem` assumes that `a` lies in a given compact
open subgroup `U` exactly when `φ (e a)` is trivial. The preimage of the
kernel is then `U`, so the homeomorphism gives openness and compactness of
the kernel and identifies its pullback `kernelAt` with `U`. In the local
mass application `Q` is the Frobenius-fixed group, `T` the stabilizer in
`Q`, and the homomorphism is the Picard quotient restricted by
`Counting.includeStabilizer`. Identifying the membership test with
integrality for the chosen model is a separate geometric hypothesis.
