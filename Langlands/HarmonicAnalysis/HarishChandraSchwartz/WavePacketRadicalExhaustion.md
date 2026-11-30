# Exhaustion of the radical integral at a contracting Iwahori level

`tendsto_radicalIntegral_of_iwahoriContraction` is the radical integral
limit in formula (1) of Waldspurger's proof of VI.4.1. Let `G` be a
locally compact group, `U` a closed subgroup normalized by a subgroup
`M`, and `μ` a regular Haar measure on `U`. Let `H` be an open subgroup
with an Iwahori contraction `IsIwahoriContraction H U M Ubar a` by an
element `a` of `M`, and let `δ` be the modulus of the conjugation action
of `M` on `U` (`HaarModulus.closedRestrictCharacter`). For every
`μ`-integrable `f : U → ℂ`,

`δ(a)⁻ⁿ ∫_{u ∈ U, u ∈ H} f(a⁻ⁿ u aⁿ) dμ(u) → ∫_U f dμ` as `n → ∞`.

Conjugation by `a⁻ⁿ` carries the trace `H ∩ U` onto `a⁻ⁿ (H ∩ U) aⁿ`.
The contraction of `H ∩ U` by `a` makes these images increasing in `n`,
and the exhaustion clause of the Iwahori contraction makes their union
all of `U`. The conjugation character scales `μ` under this change of
variables by `δ(a)ⁿ`. The limit then follows from
`tendsto_inv_mul_setIntegral_comp` of the module
`WavePacketConstantTermLimits`.

[Waldspurger (2003), I.1 and proof of VI.4.1, printed pp. 240 and 307](https://doi.org/10.1017/S1474748003000082)
