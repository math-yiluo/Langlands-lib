# Choices for the relative transfer factor at their own point

Module `Langlands.Endoscopy.TransferFactor.ChoicePointNormalization`. It proves facts about the
choices `c : QuasiSplitChoice F K L G H` of the relative transfer factor
(`Langlands.Endoscopy.TransferFactor.Relative`) at the point `c.imageInG ∈ G(F)` that the
choices themselves determine, and at points of `G(F)` that are `G(K)`-conjugate to it. Here `K`
is a separable closure of the nonarchimedean local field `F`, `T = c.torus` with inclusion
`c.inclusion`, and `a = choiceWithTorus a₀ c.inclusion c.isMaximal` is the datum of the simply
connected cover `G_sc → G_der ⊆ G` together with `T`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
(3.4), p. 26 (the class `inv(γ_H, γ_G)` and the term `Δ_III₁`). T. Kaletha, *Rigid inner forms
of real and p-adic groups*, Ann. of Math. 184 (2016), proof of Proposition 5.6, pp. 601–606, uses
these facts when it evaluates the factor (5.1) at points `δ ∈ G(F)` attached to the choices.

## Contents

* `extend_imageInG`: the image of `c.imageInG` in `G(K)` is `torusPoints F K a` of the image of
  `c.image` in `T(K)`. This is naturality of `affinePointsTarget` along `F → K`.
* `deltaIIIOne_imageInG_eq_one`: if `c` is admissible at `(γ_H, c.imageInG)`
  (`IsQuasiSplitChoice`) and the centralizer of `c.image` in `G(K)` lies in `T(K)`
  (`CentralizerLeTorus`), then `deltaIIIOne F K a c.imageInG c.image c.sT = 1`. The trivial
  cocycle with conjugating element `h = 1` satisfies `IsInvariantCocycle`, so `inv` is the
  trivial class. The pairing of the trivial class with the fixed dual `κ` from the admissibility
  of `c` is `1`, by `exists_hom_hasTorusValue_iff`. Then `deltaIIIOneValueEq` identifies
  `deltaIIIOne` with this value.
* `deltaZero_imageInG_eq`: under the same hypotheses, `deltaZero` at `c.imageInG` equals
  `deltaQuasiSplitPart`, the product of the terms `Δ_I`, `Δ_II`, `Δ_III₂` and `Δ_IV`. It unfolds
  both definitions and uses `deltaIIIOne_imageInG_eq_one`.
* `centralizerLeTorus_of_conj`: if `c.imageInG` is `G(K)`-conjugate to a point `y` whose
  centralizer in `G(K)` is the group of `K`-points of a maximal torus, then the centralizer of
  `c.image` lies in `T(K)`. This is `centralizer_le_torusPoints_of_conj` composed with
  `extend_imageInG`.
* `isStronglyRegularPoint_imageInG`: if the centralizer of `c.image` lies in `T(K)`, then
  `c.imageInG` is strongly regular (`IsStronglyRegularPoint`), with centralizer `T(K)`. The
  reverse inclusion holds because `T(K)` is commutative.
* `exists_coverPoints_mul_torusPoints`: if `F` has characteristic zero, every `g ∈ G(K)` is
  `coverPoints F K a h * torusPoints F K a t` with `h ∈ G_sc(K)` and `t ∈ T(K)`. The
  multiplication morphism `G_der × T → G` is surjective (`derivedMaximalTorusProductSurjectivity`)
  and locally of finite type, and so is the central isogeny `G_sc → G_der`. Since `K` is
  algebraically closed (a separably closed perfect field), `K`-points lift along both morphisms
  (`AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective`).
* `IsQuasiSplitChoice.of_conj`: let `F` have characteristic zero, let `c` be admissible at
  `(γ_H, γ_G)`, let the centralizer of `c.image` in `G(K)` lie in `T(K)`, and let `γ_G' ∈ G(F)`
  satisfy `x γ_G' x⁻¹ = γ_G` in `G(K)` for some `x ∈ G(K)`. Then `c` is admissible at
  `(γ_H, γ_G')`.

## Proof of `IsQuasiSplitChoice.of_conj`

Of the conditions in `IsQuasiSplitChoice`, only `deltaIIIOne` mentions the point of `G`; the
others are copied from the hypothesis. The admissibility at `(γ_H, γ_G)` gives `h₀ ∈ G_sc(K)`
with `π(h₀) γ_G π(h₀)⁻¹ = γ_T`, where `π = coverPoints F K a` and `γ_T` is the image of
`c.image` in `G(K)`, and the fixed dual `κ` with `κ.val = scRestriction F K a c.sT`.

By `exists_coverPoints_mul_torusPoints`, `(π(h₀) x)⁻¹ = π(h₁) t₁` with `h₁ ∈ G_sc(K)` and
`t₁ ∈ T(K)`. Then `π(h₁⁻¹) = t₁ π(h₀) x`, and since `T(K)` is commutative,

`π(h₁⁻¹) γ_G' π(h₁⁻¹)⁻¹ = t₁ γ_T t₁⁻¹ = γ_T`.

For `σ ∈ Aut(K/F)`, both `γ_G'` and `γ_T` are fixed by `σ` (they come from `F`-points,
`GaloisPoint.conjugate_extend`), and `π` commutes with `σ`. So `π(σ(h₁⁻¹))` also conjugates
`γ_G'` to `γ_T`, and `exists_scTorusPoints_eq_mul_inv` gives `z(σ) ∈ T_sc(K)` whose image in
`G_sc(K)` is `h₁⁻¹ σ(h₁⁻¹)⁻¹`. Since `T_sc(K) → G_sc(K)` is injective and commutes with `σ`
(`scTorusPoints_injective`, `scTorusPoints_smul`), `z` is a cocycle. It is locally constant because
`σ ↦ σ(h₁⁻¹)` is (`LocalDuality.InnerFormGalois.isLocallyConstant_smul`) and `T_sc(K) → G_sc(K)` is
injective. So the class of `z` satisfies `IsInvariantClass` at `γ_G'` with the conjugating element
`h₁⁻¹`, and `exists_isDeltaIIIOneValue` with the same `κ` gives a value of `Δ_III₁` at
`(γ_G', c.image)`.
