import Langlands.Endoscopy.Weighted.PairedTransfer
import Langlands.Endoscopy.Weighted.PairedMatchingProof
import Langlands.Endoscopy.Weighted.RegularLieComparisonProof

/-! # Common change of measure in the paired transfer -/

noncomputable section
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard
open scoped NNReal

namespace Langlands.Endoscopy.Weighted

universe u v w s

namespace PairedLieEvaluation

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type w} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} (X : PairedLieEvaluation M π)
  (hp : GoodPrime ψ (ringChar (LocalField.ResidueField F)))
  (hu : ParameterUnits ψ (SeparableClosure F))

include hp hu

theorem mass_eq (b : RegularParameter π ρ.first M.first) :
    reductionMass (X.first b).e = reductionMass (X.second (X.j b)).e := by
  obtain ⟨w, hw, _⟩ := X.matched b
  have hc := (X.first b).compatible M X.units (X.second (X.j b)) hu.2.1 w hw
  have h := (pairedReductionHaar ψ _ _ (X.first b).hT (X.second (X.j b)).hT hp hc).2.1
  rw [reductionMass_trans] at h
  exact h

theorem normalized (b : RegularParameter π ρ.first M.first) :
    ∃ a : ℝ≥0, 0 < a ∧ X.S b = (a : ℂ)⁻¹ * (X.first b).reductionValue ∧
      X.T (X.j b) = (a : ℂ)⁻¹ * (X.second (X.j b)).reductionValue :=
  ((regularLieNormalization M π X.units X.j X.first X.second hp hu.2.1
    X.maps).2.2.2.1 b _ _).mp (X.matched b)

theorem regular_of_integral (hi : ∀ b, b.Integral ↔ (X.j b).Integral)
    (hs : X.Supported) (h : X.IntegralIdentity) :
    PairedRegularIdentity M π X.j X.S X.T := by
  intro b
  by_cases hb : b.Integral
  · exact h b hb
  obtain ⟨a, _, hS, hT⟩ := X.normalized hp hu b
  rw [hS, hT, (hs.1 b).zero hb, (hs.2 (X.j b)).zero (mt (hi b).mpr hb),
    mul_zero, mul_zero]

end PairedLieEvaluation

private theorem rescale (a d : ℝ≥0) (ha : 0 < a) (z : ℂ) :
    (d : ℂ)⁻¹ * z = ((a / d : ℝ≥0) : ℂ) * ((a : ℂ)⁻¹ * z) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  rw [div_eq_mul_inv, mul_comm (a : ℂ), mul_assoc, ← mul_assoc (a : ℂ),
    mul_inv_cancel₀ ha', one_mul]

section

-- The universe parameters of `PairedTransferStatement`, in its order.
universe u_1 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_2 u_20 u_21 u_22 u_23 u_24
  u_25 u_26 u_27 u_28 u_29 u_3 u_30 u_31 u_32 u_33 u_34 u_4 u_5 u_6 u_7 u_8 u_9

theorem pairedTransfer {A : BasedDatum.{u_1,u_2,u_3}} {B : BasedDatum.{u_4,u_5,u_6}}
    {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation.{u,w,u_7,u_8,u_9,u_10,u_11,u_12,u_13,u_14,u_15,u_16,u_17,u_18,
      u_19,u_20,u_1,u_2,u_3,u_4,u_5,u_6} M π)
    (Y : PairedLieEvaluation.{s,w,u_21,u_22,u_23,u_24,u_25,u_26,u_27,u_28,u_29,u_30,u_31,u_32,
      u_33,u_34,u_1,u_2,u_3,u_4,u_5,u_6} M π') :
    PairedTransferStatement M P Q X Y := by
  intro hlt
  obtain ⟨hp, hp', hu, hu', h⟩ := (pairedMatching M k π L P.frame.card Q.frame.card hlt).2 P Q
  have hpair := (h X.units Y.units).2.2 X.j Y.j X.maps Y.maps
  refine ⟨hpair, ?_⟩
  obtain ⟨hi, hi', hm, hi₂, cover, cover'⟩ := hpair
  let := ringChar.charP k
  have hg := (pairedPrimeBound_conditions ψ (CharP.char_is_prime k _) hlt).1
  obtain ⟨hmass, hcomp, _⟩ := regularLieComparison P Q X.first Y.first M.levi₁
    (hg.weyl_unit (le_max_left _ _) ρ.first)
  refine ⟨fun b c hbc => ⟨X.mass_eq hp hu b, Y.mass_eq hp' hu' c, hmass b c hbc⟩, ?_⟩
  intro hord
  obtain ⟨_, hcomp₂, _⟩ := regularLieComparison P Q X.second Y.second M.levi₂
    (hg.weyl_unit (le_max_right _ _) ρ.second)
  have hint (b c) (hbc : RegularParameter.Matches P Q b c) : b.Integral ↔ c.Integral :=
    (hi b).trans ((hi₂ b c hbc).trans (hi' c).symm)
  have scale (b c) (hbc : RegularParameter.Matches P Q b c) (hb : b.Integral) :
      ∃ a : ℝ≥0, 0 < a ∧ Y.S c = (a : ℂ) * X.S b ∧
        Y.T (Y.j c) = (a : ℂ) * X.T (X.j b) := by
    have hc := (hint b c hbc).mp hb
    have h₁ := hcomp hord.1 b c hbc hb hc
    have h₂ := hcomp₂ hord.2 _ _ ((hm b c).mp hbc) ((hi b).mp hb) ((hi' c).mp hc)
    obtain ⟨a, ha, hS, hT⟩ := X.normalized hp hu b
    obtain ⟨d, hd, hS', hT'⟩ := Y.normalized hp' hu' c
    refine ⟨a / d, div_pos ha hd, ?_, ?_⟩
    · rw [hS', hS, h₁, rescale a d ha]
    · rw [hT', hT, h₂, rescale a d ha]
  have pointwise (b c) (hbc : RegularParameter.Matches P Q b c) (hb : b.Integral) :
      X.S b = (ρ.coefficient M : ℂ) * X.T (X.j b) ↔
      Y.S c = (ρ.coefficient M : ℂ) * Y.T (Y.j c) := by
    obtain ⟨a, ha, hS, hT⟩ := scale b c hbc hb
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [hS, hT, mul_left_comm (ρ.coefficient M : ℂ) (a : ℂ), mul_right_inj' ha']
  have transfer : X.IntegralIdentity ↔ Y.IntegralIdentity := by
    constructor
    · intro hX c hc
      obtain ⟨b, hbc, _⟩ := cover' c
      have hb := (hint b c hbc).mpr hc
      exact (pointwise b c hbc hb).mp (hX b hb)
    · intro hY b hb
      obtain ⟨c, hbc, _⟩ := cover b
      exact (pointwise b c hbc hb).mpr (hY c ((hint b c hbc).mp hb))
  have forward := fun hs hX => Y.regular_of_integral hp' hu' hi' hs (transfer.mp hX)
  have backward := fun hs hY => X.regular_of_integral hp hu hi hs (transfer.mpr hY)
  exact ⟨scale, transfer, forward, backward, fun hs hs' =>
    ⟨fun hX => forward hs' (fun b _ => hX b), fun hY => backward hs (fun c _ => hY c)⟩⟩

end

end Langlands.Endoscopy.Weighted
