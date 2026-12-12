# Genuine central characters in rank two with twist zero

The relation between the two central characters in
`KPRankTwoLocalCorrespondenceStatement` uses the element `scalarPowerLift G n z`,
the cocycle section at the scalar matrix with entry `zⁿ`. This module builds the
homomorphism `rankTwoScalarPowerHom` with those values in the centre and proves
that restriction along it identifies genuine central characters for a fixed
`ε` with characters of `Fˣ` trivial on `μ_n(F)`. Characters here are group
homomorphisms to `ℂˣ`. No continuity hypothesis or conclusion is involved.

## Construction and proofs

Let `G` be a central cocycle on `GL₂(F)` with coefficients in `μ_n(F)`
whose diagonal values are `torusPairing H 0` for a bimultiplicative `H`.
Assume the coefficients have exponent dividing `n`.

* `rankTwo_scalarPowerLift_mul` evaluates `G` at two scalar powers.
  The first diagonal argument is itself an `n`-th power, so bimultiplicativity
  and the exponent condition give cocycle value one. Together with
  `scalarPowerLift_mem_center` this gives `rankTwoScalarPowerHom`.
* `rankTwo_centralCharacter_restrict` composes any central character with
  that map. The result is trivial on `μ_n(F)` because the section at the
  identity is the identity.
* `rankTwo_centralCharacter_existsUnique` assumes in addition that `n` is
  nonzero in `F`, `H` is skew and its left radical is exactly the subgroup
  of `n`-th powers. The map from `μ_n(F) × Fˣ` sending `(a,z)` to
  `inl G a * scalarPowerLift G n z` is surjective onto the centre by
  `cover_mem_center_iff_scalar_power`, since the scalar exponent
  `r − 1 + 2rc` is one. Membership in its kernel forces `a = 1` and
  `zⁿ = 1` by the two coordinates. Thus `(a,z) ↦ ε(a) ω(z)` descends for
  every `ω` trivial on `μ_n(F)`. Surjectivity gives uniqueness.

For the local correspondence, `rankTwo_untwisted_diagonal` derives the
required diagonal formula from `steinbergKPCocycle_diagonal` and the triviality
of the determinant twist with parameter zero. The Hilbert pairing and its
inverse satisfy the skew and radical hypotheses by
`hilbertNormResiduePairing_skew` and `hilbertNormResiduePairing_radical`.
These are algebraic consequences of the Library's cover and symbol formulas.
They concern the central compatibility part of the correspondence only.
