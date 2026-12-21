import Langlands.Stabilization.Global.Hecke
import Langlands.Stabilization.Spectral.AdelicUnitTest
import Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateProof
import Langlands.Analysis.Local.CompactQuotientSmoothTraceClassReduction

/-! # Restricted symmetric tests for the discrete spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.Stabilization.Global Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

section

variable {J H : Type*} [Group J] [MeasurableSpace J] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Representation ℂ J H)
  (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (m : Measure J)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) m)

private theorem action_zero :
    SelectedTrace.action ρ hρ m hm 0 (integrable_zero _ _ _) = 0 :=
  integratedIsometricAction_zero m (boundedAction ρ hρ) hρ hm

private theorem action_add (f g : J → ℂ) (hf : Integrable f m) (hg : Integrable g m) :
    SelectedTrace.action ρ hρ m hm (f + g) (hf.add hg) =
      SelectedTrace.action ρ hρ m hm f hf + SelectedTrace.action ρ hρ m hm g hg :=
  integratedIsometricAction_add m (boundedAction ρ hρ) hρ hm f g hf hg

private theorem action_smul (z : ℂ) (f : J → ℂ) (hf : Integrable f m) :
    SelectedTrace.action ρ hρ m hm (z • f) (hf.smul z) =
      z • SelectedTrace.action ρ hρ m hm f hf := by
  apply ContinuousLinearMap.ext
  intro x
  change (∫ g, (z • f) g • ρ g x ∂m) = z • ∫ g, f g • ρ g x ∂m
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

end

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
  (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (V : Finset (FinitePlace F))

local notation "A" => AdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure A)

/-- Integrable restricted tensors with a smooth compactly supported infinite factor. -/
def tensors : Set (A → ℂ) :=
  {f | Integrable f μ ∧
    ∃ (b : InfiniteAdelicGroupPoints F G → ℂ)
      (a : ∀ p : FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p))),
      (letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
       letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
       ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞ b) ∧
      HasCompactSupport b ∧ f = restrictedAdelicTest L V b a}

/-- At the displayed places impose the Hecke and symmetry conditions on the
linear combination. Outside them each tensor uses the unscaled unit. -/
def AllowedTest (f : A → ℂ) : Prop :=
  f ∈ D.atLevel L V ⊓ D.symmetric σ ∧ f ∈ Submodule.span ℂ (tensors hsmooth L V)

variable {hsmooth D σ L V} {f : AdelicGroupPoints F G → ℂ}

theorem AllowedTest.integrable (h : AllowedTest hsmooth D σ L V f) : Integrable f μ := by
  obtain ⟨-, hf⟩ := h
  induction hf using Submodule.span_induction with
  | mem _ h => exact h.1
  | zero => exact integrable_zero _ _ _
  | add _ _ _ _ h k => exact h.add k
  | smul c _ _ h => exact h.smul c

theorem AllowedTest.unitOff (h : AllowedTest hsmooth D σ L V f) : IsUnitOff L V f := by
  classical
  obtain ⟨-, hf⟩ := h
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, b, a, _, _, rfl⟩ := h
    refine ⟨fun g x => b g * ∏ p : V, a p.val (x p), ?_⟩
    funext x
    simp only [restrictedAdelicTest, Set.indicator_apply]
    rw [← Finset.prod_attach V (fun p => a p (atPlace F G (.inr p) x)), Finset.attach_eq_univ]
  | zero => exact ⟨0, by ext; simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨b, rfl⟩ := h
    obtain ⟨c, rfl⟩ := k
    refine ⟨b + c, ?_⟩
    funext x
    simp only [Pi.add_apply, Set.indicator_apply]
    split <;> simp
  | smul c _ _ h =>
    obtain ⟨b, rfl⟩ := h
    refine ⟨c • b, ?_⟩
    funext x
    simp only [Pi.smul_apply, Set.indicator_apply]
    split <;> simp

theorem AllowedTest.enlarge (h : AllowedTest hsmooth D σ L V f)
    (hL : ∀ p, IsCompact (L p : Set (PlaceGroupPoints F G (.inr p))))
    {T : Finset (FinitePlace F)} (hV : V ⊆ T) : AllowedTest hsmooth D σ L T f := by
  classical
  refine ⟨⟨⟨h.1.1.1, fun k hk => h.1.1.2 k ?_⟩, h.1.2⟩, ?_⟩
  · refine ⟨hk.1, fun p hp => hk.2.1 p (hV hp), fun p _ => ?_⟩
    by_cases hp : p ∈ T
    · rw [hk.2.1 p hp]
      exact (L p).one_mem
    exact hk.2.2 p hp
  · refine Submodule.span_mono (s := tensors hsmooth L V) ?_ h.2
    rintro _ ⟨hi, b, a, hb, hc, rfl⟩
    exact ⟨hi, b, _, hb, hc, (restrictedAdelicTest_enlarge L hL hV b a).symm⟩

/-- Trace class on each selected Hilbert space, including residual classes. -/
theorem AllowedTest.traceClass (h : AllowedTest hsmooth D σ L V f) (hG : IsConnectedReductive G)
    (ν : CanonicalInfinitesimalCharacter F G hsmooth) (c : A → ℂ) :
    IsTraceClass (summandCompression (SelectedTrace.space (levelSelectedParts hG hsmooth ν L V c))
      (canonicalIntegratedAction F G hG f h.integrable)) := by
  let E := SelectedTrace.space (levelSelectedParts hG hsmooth ν L V c)
  suffices ∃ hi : Integrable f μ,
      IsTraceClass (summandCompression E (canonicalIntegratedAction F G hG f hi)) by
    exact this.choose_spec
  obtain ⟨-, hf⟩ := h
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨hi, b, a, hb, hc, rfl⟩ := h
    exact ⟨hi, (levelSelected_ordinary hG hsmooth ν L V c b a hi
      (levelSelectedTranslateEstimate F G hG d hsmooth ν L V c b a hb hc hi)).1⟩
  | zero =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [← CanonicalSelectedTrace.action_eq, action_zero]
    simpa [summandCompression] using (isTraceClass_zero (E := E))
  | add f g _ _ h k =>
    obtain ⟨hf, ht⟩ := h
    obtain ⟨hg, hu⟩ := k
    refine ⟨hf.add hg, ?_⟩
    rw [← CanonicalSelectedTrace.action_eq, action_add, CanonicalSelectedTrace.action_eq,
      CanonicalSelectedTrace.action_eq]
    simpa only [summandCompression, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      using isTraceClass_add _ _ ht hu
  | smul z f _ h =>
    obtain ⟨hf, ht⟩ := h
    refine ⟨hf.smul z, ?_⟩
    rw [← CanonicalSelectedTrace.action_eq, action_smul, CanonicalSelectedTrace.action_eq]
    simpa only [summandCompression, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      using isTraceClass_smul z _ ht

end Langlands.Endoscopy.GlobalPacket.Exhaustion
