import Langlands.Stabilization.Spectral.CanonicalSliceTransfer

/-! # Transfer of separation to the canonical level selection -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.SelectedFourier

namespace Langlands.Stabilization.Spectral

universe u z

private theorem change_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (W W' : Submodule ℂ E) [CompleteSpace W] [CompleteSpace W']
    (hW : W = W') (T T' : E →L[ℂ] E) (hT : T = T') (x y : ℂ)
    (h : IsTraceClass (summandCompression W T) ∧ x = operatorTrace (summandCompression W T) + y) :
    IsTraceClass (summandCompression W' T') ∧ x = operatorTrace (summandCompression W' T') + y := by
  subst W' T'
  exact h

private theorem span_eq_of_rep_eq {G E : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ σ : Representation ℂ G E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hσ : ∀ g x, ‖σ g x‖ = ‖x‖) (he : ρ = σ)
    (parts : ∀ (π : Representation ℂ G E) (hπ : ∀ g x, ‖π g x‖ = ‖x‖), Set (isotypicParts π hπ)) :
    selectedSpan (parts ρ hρ) = selectedSpan (parts σ hσ) := by
  subst σ
  rfl

theorem canonicalSliceTransfer : CanonicalSliceTransferStatement.{u, z} := by
  classical
  intro F _ _ G _ _ d hsmooth hG A _ _ _ B s L V hcompact m _ hm J test hf I R r
  have htriv (h : B.ξ = 1) : r = s := by
    simp only [r, canonicalLabel, ite_eq_left h]
  refine ⟨htriv, ?_⟩
  intro hsep t
  let _ := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let _ := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let _ := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let M := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
  let _ : LieGroup M (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  let incl := (ofInfinite F G).toMonoidHom
  let K := CanonicalSelectedTrace.outside (G := G) L V
  let ρ := canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG
  have hW : selectedSpan (s.parts L V B.action B.norm_action) =
      selectedSpan (levelSelectedParts hG hsmooth r.ν L V r.c) := by
    by_cases h : B.ξ = 1
    · rw [htriv h]
      have he : B.action = ρ := by
        ext g x
        rw [Datum.action, characterTwist_apply, h, MonoidHom.one_apply, Circle.coe_one, one_smul]
      exact span_eq_of_rep_eq _ ρ B.norm_action (norm_canonicalL2RightAction hG) he (s.parts L V)
    have hK : ∀ x ∈ K, B.ξ x = 1 :=
      fun x hx => B.normOne x (compactSubgroup_le_normOneSubgroup F G K hcompact hx)
    have hsm : ContMDiff M 𝓘(ℝ, ℂ) ∞ (fun x => (B.ξ (incl x) : ℂ)) := by
      let ψ := Circle.toUnits.comp (B.ξ.comp incl)
      have hψ : Continuous ψ := by
        apply Units.isEmbedding_val₀.continuous_iff.mpr
        exact continuous_subtype_val.comp (B.continuous_ξ.comp (ofInfinite F G).continuous)
      have hs := LinearLieGroup.finiteDimensionalUnitHomSmooth
        (InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G)
        ℂ Measure.haar ψ hψ
      exact Units.contMDiff_val.comp hs
    let ℓ := twistDifferential M B.ξ incl
    have hℓ := twistDifferential_lie M (χ := B.ξ) («ι» := incl) hsm
    have hr : r = ⟨s.ν.comp (centerShift (-ℓ) (neg_lie_eq_zero hℓ)),
        fun g => (B.ξ g : ℂ)⁻¹ * s.c g⟩ := by
      simp only [r, canonicalLabel, ite_eq_right h]
      rfl
    have hν : r.ν.comp (centerShift ℓ hℓ) = s.ν := by
      rw [hr]
      apply AlgHom.ext
      intro z
      change s.ν (centerShift (-ℓ) _ (centerShift ℓ _ z)) = s.ν z
      apply congrArg s.ν
      simpa only [neg_neg] using centerShift_neg (-ℓ) (neg_lie_eq_zero hℓ) z
    have hc : (fun g => (B.ξ g : ℂ) * r.c g) = s.c := by
      rw [hr]
      funext g
      exact mul_inv_cancel_left₀ (Circle.coe_ne_zero _) _
    have hspace := selectedSubspace_characterTwist_of_contMDiff M
      (norm_canonicalL2RightAction hG) (χ := B.ξ) («ι» := incl) hsm r.ν (awayPoints F G V) r.c hK
    rw [hν, hc] at hspace
    exact hspace
  refine change_span _ _ hW _ _ ?_ (I t) (R t) (hsep t)
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, integratedOperator_apply, Datum.action,
    characterTwist_apply, shift, one_mul, smul_smul, mul_comm]

end Langlands.Stabilization.Spectral
