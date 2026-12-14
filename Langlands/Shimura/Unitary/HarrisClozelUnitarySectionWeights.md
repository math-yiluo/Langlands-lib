# Section weights for the unitary norm character

`positionExponent` is the integer matrix exponent supported at a single diagonal position at one CM place above a rational prime. The norm on exponents sends it to the position cocharacter in `UnitaryUnramifiedBaseChange`. Decomposing an exponent tuple into these generators gives `unitaryNormCharacter_prod`.

`unitaryPosition_sectionWeight` computes the normalized spherical section weight at a single CM place for the tuple of `unitaryPositionValue` used to define `unitaryBaseChangeEigenvalues`. The square root of the local cardinality $p^{f_w}$ contributes a power of the positive square root of $p$. The ordered-pair sum formula `pairSum_eq` shows that this power cancels the normalizing powers in the position values. The remaining factors are powers of the torus character at the position points.

Multiplication over the places gives `unitaryNormCharacter_sectionWeights`. This is a calculation with exponents, derived from the section normalization of `KottwitzSplitChartSatakeWeights` and the unitary position values. It connects the unnormalized character in the linear coset sum with the normalized eigenvalue tuples.
