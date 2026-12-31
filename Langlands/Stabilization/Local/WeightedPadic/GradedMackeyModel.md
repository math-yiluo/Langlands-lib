# The compact model at a unitary parameter

`series_model` verifies the `Model` condition of
[GradedMackeyCells](GradedMackeyCells.md) for a series at any imaginary
parameter $s$, with inducing pair $\tau_s$ from
[TemperedOmegaTwist](TemperedOmegaTwist.md).

To compare the two covariance laws, the character of ordinary conjugation
on the radical by $i(m)$ is $(r(m)/r(1))^2$ by `char_ordinaryAd` of
[TemperedSectionEmbedding](TemperedSectionEmbedding.md). Identifying the
Borel structures used for this character and taking the positive square
root gives `half_ratio`. The ordinary half modulus on the parabolic
factors through its Levi projection since the radical is unimodular.
On $i(m)u$ this projection is $m$, and $\tau_s(m)$ includes the required
phase. Thus evaluation of any smooth induced function satisfies the
section covariance law. Smoothness also gives local constancy, proving
`eval_mem`.

The embedding of [InducedSections](InducedSections.md) lands in compact
induction because the projected support is closed in the compact parabolic
quotient. Given a compactly induced function, take its section at $s$ by
`eval_mem`, then apply the inverse of the given equivalence $R_s$ to get
a vector in the common compact picture. This is a preimage under the
embedding, so the embedding gives a linear equivalence. Right translation
agrees by `Induces`. For the remaining operator identity, apply its twisted
law with both the translating element and the Levi variable equal to one.
The height is zero and the phase is one, leaving precisely
$\omega(y')r(1)A$ at $y=z\alpha(y')$.
