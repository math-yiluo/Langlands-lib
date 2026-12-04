# Determinant-power restrictions of segment constituents

The covariance formula for normalized induction commutes with a smooth
ambient twist that is trivial on the lifted radical. Every character
trivial on the determinant-power preimage has that property, because the
radical projects to determinant one. `kpNormalizedInductionPowerTwistIso`
expresses this comparison on the actual covered parabolic functors.

`exists_kpInducedPowerTwistIso_of_tensor_products` works over a
nonarchimedean local field `F` with `n` nonzero in `F`, for a nonempty block
shape `B` of `r` and locally split covers with coefficients `μ_n(F)`. The
ambient cocycle `σ` and the twisted block cocycles `twistedBlockCocycle B κ H
c i` satisfy the Kazhdan–Patterson torus formula `torusPairing H c` for one
common parameter `c`. The symbol `H : Fˣ →* Fˣ →* μ_n(F)` is skew,
`H b a = (H a b)⁻¹`, and its left radical is the subgroup of `n`th powers:
`H a b = 1` for every `b` exactly when `a` is an `n`th power. The block
factors are irreducible genuine representations. Let `A` and `A'` be
metaplectic tensors of these same factors (`IsGenuineMetaplecticTensorProduct`)
for two comparisons `m`, `m'` and two ambient central characters `ω`, `ω'`.
Comparison-cochain invariance puts both tensors over the comparison `m`.
Under the hypotheses above, the ratio of their ambient central characters
extends to a smooth twist of the cover trivial on the ambient
determinant-power preimage. Twisting the first tensor gives a realization with
the second central character, so uniqueness at that character identifies
the twisted normalized induction of `A` with the normalized induction of `A'`.

The irreducible socle and head relations commute with a character twist
and with transport through an ambient isomorphism. In
`IsKPSegmentSocle.nonempty_detPowerEquiv` and
`IsKPSegmentHead.nonempty_detPowerEquiv`, the family of covers `K s`
multiplied by `determinantTwist H c` satisfies the same torus formula in every
rank, `H` is skew with left radical the `n`th powers, and the segment factors
are irreducible. For a fixed segment `Δ` in this family, take two supplied
socles `Z` and `Z'` (`IsKPSegmentSocle`) for ambient characters `ω` and `ω'`.
The twisted socle `Z` has the same strong socle as the second induction, so it
is equivalent to `Z'` after the twist. The same reasoning applies to two
supplied heads (`IsKPSegmentHead`). Restricting to the subgroup lying over
matrices with `n`th-power determinant removes the twist. Thus any two supplied
socles, or any two supplied heads, are equivalent as representations of that
subgroup. This is the fixed-segment case of the weak-equivalence observation
after Kaplan, Lapid and Zou, Definition 7.3, whose twists through the
determinant by characters of `Fˣ/(Fˣ)^n` are those of their Definition 4.2 and
Remark 4.4. It permits varying the inner central characters in the subsegment
formulas.
