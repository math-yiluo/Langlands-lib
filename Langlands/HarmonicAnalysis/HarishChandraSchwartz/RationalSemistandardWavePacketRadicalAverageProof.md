# Radical truncation of an actual semistandard wave packet

This module proves `RadicalTruncationLimitStatement`, the normalized
radical truncation limit of Waldspurger VI.4.1(1)–(2), as the theorem
`rationalSemistandardWavePacketRadicalLimit`. It keeps the literal
radical and Levi of the target parabolic, the given regular Haar measure
`muU` on the radical and its mass on the trace of `H`, and the
independent field and representation-carrier universes of the statement.

## Translation of the actual packet

The actual smooth orbit sections carry the product action on their
induced coefficient functions. `componentCoefficient_smoothAction` gives
its translation law after descent to each orbit point: the coefficient
of `(g₁, g₂) · v` at `x` is the coefficient of `v` at `g₂⁻¹ x g₁`.
`GlobalSynthesis.componentPacket_translate` applies the same law under the actual
density-weighted synthesis integral of VI.3, since the density does not
depend on the section.

## The finite average

`integral_componentPacket_radicalTrace_pow_eq` realizes the averaging
step of VI.4.1(2). Let `H` be a compact open subgroup with an Iwahori
contraction by a Levi element `b`, and let `v` be fixed by the first
action of `H`. Then the integral over the trace `H ∩ U` of the packet
along `x * u * b ^ n` is the Haar mass of the trace times the packet at
`x` of the `n`th power of compact compression by `b` applied to `v`.
The proof applies `integral_radicalTrace_mul_pow_eq` of the module
`WavePacketRadicalAverage` to the smooth first action. The linear
functional there is the actual packet map followed by evaluation at `x`,
and `GlobalSynthesis.componentPacket_translate` turns the first-factor translate by
`u * b ^ n` into right translation of the argument.

## The limit

`rationalSemistandardWavePacketRadicalLimit` takes an Iwahori
contraction `(H, b, Ubar)` of the literal radical and Levi, a Levi point
`m`, and a section `v` whose translate `w = (1, m⁻¹) · v` is fixed by the
first action of `H`; the packet of `v` is integrable along `m U`.
`tendsto_radicalIntegral_of_iwahoriContraction` of the module
`WavePacketRadicalExhaustion`, applied to `u ↦ packet v (m u)` and the
measure `muU`, gives the convergence of the inverse powers of the radical
modulus at `b` times the integrals over `H ∩ U` of this function composed
with conjugation by `b⁻ⁿ`, to its integral over the whole radical. The
modulus there is `HaarModulus.closedRestrictCharacter`, which is
`semistandardUnipotentModulus` by definition. Multiplying by the constant
`√δ(m)` gives the normalized constant term `constantTermInd muU δ
(packet v) 1 m` as the limit, after unfolding `constantTermInd` and
`translate_one_one`.

Each term of the sequence is then identified with the term of the
statement. By `GlobalSynthesis.componentPacket_translate`, the value
`packet v (m b⁻ⁿ u bⁿ)` is `packet w (b⁻ⁿ u bⁿ)`, and
`integral_componentPacket_radicalTrace_pow_eq` at `x = b⁻ⁿ` replaces the
integral over the trace by the trace mass times the packet of the
compressed section at `b⁻ⁿ`.

[Waldspurger (2003), VI.3 and VI.4.1, printed pp. 302 and 306–307](https://doi.org/10.1017/S1474748003000082)
