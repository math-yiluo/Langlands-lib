# Proof of dependence on the adjacent difference

The theorem `adjacentCompactPresentationShift` proves
`AdjacentCompactPresentationShiftStatement`. Fix the adjacent swap of slots
`l` and `l + 1`, a parameter system `S`, an element `a` of `Fˣ`, which fixes
the additive character `ψ_a`, and blocks `π`. Assume that `P` is a normalized presentation of the adjacent
operator for these data. Let `s` and `t` have the same adjacent difference,
and let `f` be a K-finite section at exponent zero.

The proof translates the entire parameter space by
the difference of the two given parameters. This translation preserves the
adjacent difference and the two scalar normalizing factors. There is a
nonempty open set where the unnormalized integral converges and the
numerator of the normalizing factor is nonzero.

On that set, `adjacentCompactIntegralShift` compares the two integral values
after changing the inducing exponents. The compact restriction is unchanged
by that change. Substitution in the cleared normalization identity therefore
gives equality after cross multiplication by the two denominators of the
normalized presentation. Each cleared chart evaluation is entire, so the
identity theorem extends the equality to every parameter.
