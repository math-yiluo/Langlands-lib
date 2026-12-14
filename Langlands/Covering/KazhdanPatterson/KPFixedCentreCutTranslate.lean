import Langlands.Covering.KazhdanPatterson.KPFixedCentreCutCoefficient
import Langlands.Analysis.CompactlySupportedTranslateAverage

/-! # Inserting local operators into central tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.KPTraceCentralTest

open MeasureTheory Set Langlands.Analysis
open scoped Pointwise CompactlySupported

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] {Γ : Subgroup G} (t : KPTraceCentralTest Γ)
  {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (η : Measure X) [IsFiniteMeasureOnCompacts η] (j : C(X, G)) (a : C_c(X, ℂ))
local notation "Z" => Subgroup.center G

/-- Insert a compactly supported family of left translates, retaining the central data. -/
def translate : KPTraceCentralTest Γ :=
  let b : C_c(G, ℂ) := ⟨⟨t.f, t.continuous⟩, t.compact⟩
  let c := compactlySupportedLeftTranslateAverage η j a b
  { t with f := c, continuous := c.continuous, compact := c.hasCompactSupport }

variable [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space X] [SecondCountableTopology X] [SFinite η]

private theorem translate_average {u : Z → ℂ} (hu : Continuous u) (g : G) :
    (∫ z, (t.translate η j a).f (z.val * g) * u z ∂t.μ) =
      ∫ x, a x * (∫ z, t.f (z.val * ((j x)⁻¹ * g)) * u z ∂t.μ) ∂η := by
  let := t.finite
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaFinite t.μ := by infer_instance
  let I := fun (z : Z) (x : X) => a x * t.f ((j x)⁻¹ * (z.val * g)) * u z
  have hI : Continuous (Function.uncurry I) :=
    ((a.continuous.comp continuous_snd).mul (t.continuous.comp
      ((j.continuous.comp continuous_snd).inv.mul
      ((continuous_subtype_val.comp continuous_fst).mul_const g)))).mul (hu.comp continuous_fst)
  have hs : HasCompactSupport (Function.uncurry I) := by
    have hK := (((a.hasCompactSupport.image j.continuous).mul t.compact.isCompact).mul
      (isCompact_singleton (x := g⁻¹)))
    apply HasCompactSupport.of_support_subset_isCompact
      ((hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hK).prod a.hasCompactSupport)
    rintro ⟨z,x⟩ h
    have ha : a x ≠ 0 := fun h0 => h (by simp [I, h0])
    have hf : t.f ((j x)⁻¹ * (z.val * g)) ≠ 0 := fun h0 => h (by simp [I, h0])
    refine ⟨⟨z.val * g, ⟨j x, ⟨x, subset_closure ha, rfl⟩, _, subset_closure hf,
      mul_inv_cancel_left _ _⟩, g⁻¹, rfl, ?_⟩, subset_closure ha⟩
    exact mul_inv_cancel_right _ _
  have he := integral_integral_swap (μ := t.μ) (ν := η) (f := I)
    (hI.integrable_of_hasCompactSupport hs)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    unfold I
    rw [integral_mul_const]
    rfl
  · apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [← integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    unfold I
    rw [← mul_assoc (j x)⁻¹, Subgroup.mem_center_iff.mp z.property (j x)⁻¹, mul_assoc, mul_assoc]

theorem translate_full (g : G) : (t.translate η j a).full g =
    ∫ x, a x * t.full ((j x)⁻¹ * g) ∂η :=
  t.translate_average η j a (Units.continuous_val.comp t.continuous_char) g

theorem translate_cut (g : G) : (t.translate η j a).cut g =
    ∫ x, a x * t.cut ((j x)⁻¹ * g) ∂η := by
  have he := t.translate_average η j a
    ((Units.continuous_val.comp t.continuous_char).mul t.cutoff.1) g
  unfold cut kpTraceCutoffAverage
  change (∫ z, t.w z * ((t.translate η j a).f (z.val * g) * (t.ω z : ℂ)) ∂t.μ) =
    ∫ x, a x * (∫ z, t.w z * (t.f (z.val * ((j x)⁻¹ * g)) * (t.ω z : ℂ)) ∂t.μ) ∂η
  simpa only [Pi.mul_apply, Function.comp_apply, ← mul_assoc, mul_comm _ (t.w _)] using he

theorem translate_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (dg : Measure G) [dg.IsHaarMeasure] (R : G →* (E →L[ℂ] E))
    (hc : ∀ y, Continuous fun g => R g y) (y : E) :
    (∫ g, (t.translate η j a).cut g • R g y ∂dg) =
      ∫ x, a x • R (j x) (∫ g, t.cut g • R g y ∂dg) ∂η := by
  let := t.finite
  obtain ⟨ht, hs⟩ := kpTraceCutoffAverage_compact (Γ.subgroupOf Z) (Z).subtype t.ω t.μ
    continuous_subtype_val t.continuous_char t.cutoff t.continuous t.compact
  let b : C_c(G, ℂ) := ⟨⟨t.cut, ht⟩, hs⟩
  refine Eq.trans ?_ (integral_compactlySupportedLeftTranslateAverage_smul η j a b dg R hc y)
  apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  rw [t.translate_cut]
  rfl

end Langlands.KazhdanPatterson.KPTraceCentralTest
