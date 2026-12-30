import Langlands.Endoscopy.Tempered.KostantSplittingStatement
import Langlands.Endoscopy.Weighted.KostantNormalizationProof

/-! # The inverse splitting cocycle at a Kostant value -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo
open Weighted LocalDuality StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w i j

set_option maxHeartbeats 2400000 in
theorem kostantSplitting : KostantSplittingStatement.{u,v,w,i,j} := by
  intro F K _ _ _ _ _ _ _ T hT G _ p hp B _ _ X _ _ _ Y S z D hY hg c hc r hr
  obtain ⟨m, _, hm, _, _, _, hall⟩ :=
    (kostantNormalization F K T hT G p hp B X Y S.h S.e S.he z D hY).2 c hc r
  have hmval (σ : K ≃ₐ[F] K) : m.val σ = S.g * ((S.r σ).val * S.n σ) * S.g⁻¹ := by
    obtain ⟨⟨w, hw, _⟩, hwords⟩ := hm σ
    obtain ⟨⟨L, hL⟩, hform⟩ := hwords w hw
    apply D.group.injective
    exact (hform L hL).trans (hr σ w hw L hL).symm
  have ht : S.g⁻¹ • D.lie.symm z.vector = Y.val := by rw [← hg, inv_smul_smul]
  have hn : lcClass S.inverse S.inverse_lc = 1 := by
    apply ((hall S.g⁻¹ ht).1 _).mp
    refine ⟨S.inverse, S.inverse_lc, rfl, fun σ => ?_⟩
    change (S.e.symm ((S.e (S.raw σ))⁻¹)).val = _
    rw [map_inv, MulEquiv.symm_apply_apply, inv_inv, hmval σ]
    change (((S.r σ).val * S.n σ) * (S.g⁻¹ * σ • S.g))⁻¹ = _
    group
  refine ⟨hn, ?_⟩
  intro χ b hb
  let t : Transporter B Y := ⟨b, by
    intro σ
    rw [smul_distrib_smul, hb, Y.property]⟩
  have hv (L : ℂˣ) : (S.orbit χ L).factor (b • Y.val) = (L : ℂ) := by
    have h : (S.orbit χ L).classOf t = 1 := by
      apply Subtype.ext
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      funext σ
      change S.e ((transporterCocycle B Y t).val σ) = 1
      rw [show (transporterCocycle B Y t).val σ = 1 by
        apply Subtype.ext
        change b⁻¹ * (σ • b) = 1
        rw [hb, inv_mul_cancel], map_one]
    have e := (S.orbit χ L).factor_smul t
    rw [LieOrbitFactor.value, h, map_one, mul_one, S.base, hn, map_one, Units.val_one, mul_one] at e
    exact e
  refine ⟨hv, ?_⟩
  intro I _ E _ R s a d hd L hL
  rw [hv, hL]
  apply Finset.prod_eq_one
  intro h _
  simp [RootFactor.linear, hd h, (a h).ne_zero]

end Langlands.Endoscopy.Tempered
