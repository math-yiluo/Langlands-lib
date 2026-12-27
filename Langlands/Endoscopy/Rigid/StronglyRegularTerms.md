# The factor (5.1) only sees strongly regular points

Module `Langlands.Endoscopy.Rigid.StronglyRegularTerms`.

Kaletha's normalized factor (5.1) (T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016), §5.3) evaluates a transfer factor `Δ` of the quasi-split group only at
pairs `(γ, δ)` where `δ ∈ G(F)` is strongly regular. This module records that fact for the
Library's formalization `IsRigidFactorTerms` / `IsRigidFactorValue`
(`Langlands.Endoscopy.Rigid.TransferFactor`), together with the observation that a transfer factor
in the sense of `IsTransferFactorAt` is, at strongly regular pairs, a constant multiple of `Δ_0`
in the sense of `IsWhittakerNormalized` (`Langlands.Endoscopy.TransferFactor.Whittaker`). Both
are used to apply Proposition 5.6 of Kaletha to factors known only at strongly regular pairs.

## Transfer factors are multiples of `Δ_0` at strongly regular pairs

`IsTransferFactorAt.isWhittakerNormalized`: if `c̄` are admissible choices for `(γ̄_H, γ̄_G)`
(`IsQuasiSplitChoice`) and `Δ` satisfies `IsTransferFactorAt` at `(γ̄_H, γ̄_G)`, then
`IsWhittakerNormalized … λ Δ` holds with `λ = Δ(γ̄_H, γ̄_G) / Δ_0(γ̄_H, γ̄_G)`, `Δ_0` computed with
`c̄` (`deltaZero`).

Proof: for strongly regular `γ_G` and admissible `c`, `IsTransferFactorAt` gives
`Δ(γ_H, γ_G) = Δ(γ̄_H, γ̄_G) · (Δ_0(γ_H, γ_G; c) / Δ_0(γ̄_H, γ̄_G; c̄))`, which equals
`λ · Δ_0(γ_H, γ_G; c)` by `ring` (in Lean `x / 0 = 0`, and both sides are
`Δ(γ̄_H, γ̄_G) · Δ_0(γ_H, γ_G; c) · Δ_0(γ̄_H, γ̄_G; c̄)⁻¹`). Strong regularity is not used.

## The point `δ` of (5.1) is strongly regular

`isStronglyRegularPoint_of_centralizer`: let `δ ∈ G(F)`, `δ_K` its image in `G(K)`, and
`i_S : S → G` a maximal torus with a homomorphism `κ : S(K) → Cent_{G(K)}(δ_K)` that is bijective
and agrees with `i_S` on points. Then `δ` is strongly regular (`IsStronglyRegularPoint`, with
`T = S`, `i = i_S`): an element `g ∈ G(K)` commutes with `δ_K` exactly when it lies in the
centralizer `pointCentralizer δ_K = Subgroup.centralizer {δ_K}`, exactly when it is `κ x` for some
`x` (surjectivity of `κ`, and `κ x` lies in the centralizer), exactly when it lies in the image of
`i_S` on `K`-points.

These are conditions in the definition of `IsRigidFactorTerms` (Kaletha's requirement that `S`
be the centralizer of `δ`), so:

* `IsRigidFactorTerms.exists_isStronglyRegularPoint`: the first term `a` of (5.1) is `Δ(γ, δ)` for
  a strongly regular `δ`;
* `IsRigidFactorTerms.congr_stronglyRegular`: if `Δ₁(γ, δ) = Δ₂(γ, δ)` for every strongly regular
  `δ`, the terms of (5.1) for `Δ₁` at `(γ, δ')` are terms for `Δ₂`; only the equation `a = Δ(γ, δ)`
  changes;
* `IsRigidFactorValue.congr_stronglyRegular`: the same for the values `a · b⁻¹` of (5.1).
