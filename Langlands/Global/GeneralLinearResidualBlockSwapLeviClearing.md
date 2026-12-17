# Clearing with a source Levi translation

`blockSwapLeviIntegral F r t φ m` evaluates the ordinary two-block
intertwining integral at the identity with input $x\mapsto\varphi(mx)$,
where the Levi element $m$ is embedded block diagonally. The line parameter
twists the translated input. `HasBlockSwapPointClearing.levi` proves
`HasPairClearing` with the same self-pair criterion as for the original
section. It assumes `IsSection` and `HasBlockSwapPointClearing` for $\varphi$
alone.

The construction comes from `IsIwasawaCompact.intertwiningOperator_levi_mul`.
First lift $m$ to the standard Levi by `surjective_leviPointsHom`, then use
the inverse Weyl conjugation to obtain a point of the target Levi.
`exists_blockSwapIntertwiningOperatorOnLine_eq_family` transports the
operator formula to the two-block model on both sides. The target height
vanishes at the identity. Thus `exists_blockSwapLeviIntegral_eq` identifies
the integral with a nonzero constant times the untwisted output at a fixed
point, for every parameter. The constant is a ratio of half-modulus powers.

The remaining exponential taking the ordinary integral to that untwisted
output has norm one on the imaginary axis by
`norm_exp_blockSwapLineTargetHeight`. `HasPairClearing.exp_mul` shows
that such a factor preserves analyticity and polynomial growth of the
numerator. Its norm on a vertical strip is bounded by restricting to the
compact real segment. Multiplication by a constant then finishes the proof.
