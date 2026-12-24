import Langlands.Endoscopy.TransferFactor.WeilChoiceSplittingRealizationFromPinned
import Langlands.Endoscopy.Cover.CanonicalEmbeddingPinningChange

/-! # Pinned Weil sections on the pinned dual groups of admissible choices (proof)

This file proves `Weil.ChoiceSplittingRealizationFromPinnedStatement` (module
`TransferFactor.WeilChoiceSplittingRealizationFromPinned`) as
`Weil.choiceSplittingRealizationFromPinned`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor

section Twist

open DualTits

variable {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} [Fintype ι]
  {b : P.Base} {Γ : Type*} [Group Γ] {ρX : Representation ℤ Γ X}
  {ρY : Representation ℤ Γ Y} {q : W →* Γ}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
  {s : W → ComplexGL n}

/-- The Galois–Weyl twist of a χ-data embedding: conjugation by `s(w)` acts on the torus `j(T̂)`
as the Galois action of `w` followed by a Weyl element. -/
theorem exists_weyl_conj_of_isChiEmbedding {χ : X → W → ℂˣ} {c : W → ComplexGL n}
    (hχ : IsChiEmbedding grp P b ρX ρY q χ j x s c) (w : W) :
    ∃ ω : P.weylGroup, ∀ t, s w * j t * (s w)⁻¹ =
      j (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative)) := by
  obtain ⟨-, Λ, S, v₀, v₁, -, h⟩ := hχ
  obtain ⟨ω, m, ⟨hmT, hmc⟩, -⟩ := h w
  refine ⟨ω, fun t => ?_⟩
  have key := Cover.CanonicalEmbedding.isDualTitsElement_conj_torus hmT
    (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative))
  have e : Cover.CanonicalEmbedding.autDual P ω.val
      (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative)) =
        t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative := by
    change weylDual P ω (weylDual P ω⁻¹ _) = _
    rw [← weylDual_mul, mul_inv_cancel, weylDual_one]
  rw [e, ← hmc t] at key
  exact (mul_left_cancel (mul_right_cancel key)).symm

end Twist

namespace Weil

universe u

/-- `Cover.PinnedDualGroup.PinnedConjugationStatement` and `DeltaIIITwoChoicePinnedStatement`
give `RegularChoiceSplittingRealizationStatement`. -/
theorem choiceSplittingRealizationFromPinned :
    ChoiceSplittingRealizationFromPinnedStatement.{u} := by
  intro hC hPin F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH hD γH γG c hreg hc
  obtain ⟨v, hP, hPH, -, -, cc, ⟨hsG, hsH, cG, cH, hχG, hχH, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨⟨-, Gc, hjG, hxG⟩, -, hH, Hc, hjH, hxH⟩ :=
    hPin F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG c hreg hc
  obtain ⟨jG, x₀, G₀, hWG, -⟩ := hD.dualG
  obtain ⟨xH, hH₀, H₀, hWH, -⟩ := hD.dualH
  refine ⟨⟨Gc, ⟨hsG.section_mem, hsG.section_mul, hWG.locallyConstant, fun w => ?_⟩,
    fun t => by rw [hjG], hxG⟩, fun _ => ⟨Hc, ⟨hsH.section_mem, hsH.section_mul,
      hWH.locallyConstant, fun w => ?_⟩, fun t => by rw [hjH], hxH⟩⟩
  · obtain ⟨ω, hω⟩ := exists_weyl_conj_of_isChiEmbedding hχG w
    refine hC F K c.torus _ c.rootDatum c.base W { q with continuous_toFun := hD.continuous }
      L.toMatrixLGroup Gc w (s₀ w) (hsG.section_mem w) ⟨ω, fun t => ?_⟩ fun i hi => ?_
    · rw [hjG]
      exact hω t
    · obtain ⟨i', hi', hx⟩ := hsG.section_root w i hi
      refine ⟨i', hi', fun z => ?_⟩
      rw [hxG i hi, hxG i' hi']
      exact hx z
  · obtain ⟨ω, hω⟩ := exists_weyl_conj_of_isChiEmbedding hχH w
    refine hC F K c.torus _ c.rootDatumH c.baseH W { q with continuous_toFun := hD.continuous }
      ⟨L.n, D.group, hH⟩ Hc w (sH w) (hsH.section_mem w) ⟨ω, fun t => ?_⟩ fun i hi => ?_
    · rw [hjH]
      exact hω t
    · obtain ⟨i', hi', hx⟩ := hsH.section_root w i hi
      refine ⟨i', hi', fun z => ?_⟩
      rw [hxH i hi, hxH i' hi']
      exact hx z

end Weil

end Langlands.Endoscopy.TransferFactor
