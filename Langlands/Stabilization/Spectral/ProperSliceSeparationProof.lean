import Langlands.Stabilization.Spectral.ProperSliceSeparation
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.Global.SimilitudeSpecialUnitaryAdelic

/-! # The independent proper sum in the zero-height formula -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u w z

private theorem preservesSubgroups {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
    (h : LeviHeight.IsGeometricTwist θ) :
    (∀ g ∈ canonicalSubgroup F G, θ g ∈ canonicalSubgroup F G) ∧
    (∀ g, θ g ∈ AdelicGroupPoints.rationalSubgroup F G ↔ g ∈ AdelicGroupPoints.rationalSubgroup F G) := by
  obtain ⟨e, he⟩ := h.1
  constructor
  · intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  · intro g
    rw [he]
    change continuousMulEquivOfIso e g ∈ AdelicGroupPoints.rationalSubgroup F G ↔ _
    constructor
    · intro hg
      rw [← map_rationalSubgroup_continuousMulEquivOfIso e] at hg
      obtain ⟨x, hx, hxg⟩ := hg
      exact (continuousMulEquivOfIso e).injective hxg ▸ hx
    · intro hg
      rw [← map_rationalSubgroup_continuousMulEquivOfIso e]
      exact ⟨g, hg, rfl⟩

set_option maxHeartbeats 1400000 in
/-- For a proper Levi family and the two frequency estimates, identify the
remainder and transfer the main term to canonical level selection. -/
theorem properSliceSeparation : ProperSliceSeparationStatement.{u,w,z} := by
  intro H F _ _ G _ _ _ A _ _ _ _ _ D B κ R h S _ _ labels s L hL V J f htest P r m hm hp
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G D.hsmooth
  have hreg := H.regular H.translate H.level S s.val L hL V
  have hK := (hreg 0 0 contMDiff_const HasCompactSupport.zero).1
  have hr (t : J) : Integrable (f t) m ∧ S.FourierRegular (f t) ∧
      Integrable (fun g => B.splitTest (f t) (g, 0)) S.measure := by
    obtain ⟨a, b, ha, hb, he⟩ := htest t
    rw [he]
    obtain ⟨_, _, hi, hr', hz, _⟩ := hreg a b ha hb
    exact ⟨hi, hr', hz⟩
  have hf (t : J) := (hr t).1
  have hs (t : J) := (hr t).2.2
  obtain ⟨hθ, hΓ⟩ := preservesSubgroups R.geometric
  have : ∀ l, TopologicalSpace.SeparableSpace (R.P l).Space := fun l => (H.induced (R.P l)).1
  have hz : ∀ l x y, P.ρP l (B.lift x) y = y := fun l x =>
    (H.induced (R.P l)).2 (R.source h l) _ (B.lift_mem x)
      (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
  obtain ⟨hi, hsep⟩ := H.separation H.traceClass H.norms labels s L V B P S hθ hΓ hz f hf
    (fun t => (hr t).2.1) (fun t => hm t (hf t)) (fun t => hp t (hf t))
  obtain ⟨he, hcan⟩ := H.canonical B s.val L V hK S.measure (S.orbit B.orbit (B.action_lift hθ))
    (fun t g => B.splitTest (f t) (g, 0)) hs _ _
    |>.imp_right (fun h' => h' hsep)
  have hid {k : AdelicGroupPoints F G → ℂ} (hk : Integrable k m) (p : A) :=
    H.identification H.weights H.standard R h s.val L V hk p
  have hzero := hid (integrable_zero _ ℂ m) 0
  refine ⟨he, hzero.2.1, hzero.2.2.1, hf, hs, hi, ?_⟩
  intro T W hT hW
  have eq : (fun t => ∫ p, (selected s.val L V B P).remainder (B.test (f t))
      (B.integrable_test (hf t)) p) = fun t => ∫ p, R.mwSum h s.val L V (hf t) p T W := by
    funext t
    exact integral_congr_ae (Filter.Eventually.of_forall fun p =>
      (hid (hf t) p).2.2.2 T W hT hW)
  rw [← eq]
  exact hcan

end Langlands.Stabilization.Spectral
