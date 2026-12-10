import Langlands.Analysis.OperatorTraceProof
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Conjugate compression of an integrated operator -/

noncomputable section

set_option autoImplicit false

open Langlands.Analysis.OperatorIdeals MeasureTheory MeasureTheory.Measure

namespace Langlands.RealReductive

variable {G E V : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : G →* (V →L[ℂ] V)) (i : E →L[ℂ] V) (p : V →L[ℂ] E)

/-- Carry an operator to the representation space `E` using the conjugated inclusion
and retraction. -/
def conjugateCompressionAlong (T : V →L[ℂ] V) (g : G) : E →L[ℂ] E :=
  (p.comp (ρ g⁻¹)).comp (T.comp ((ρ g).comp i))

variable [CompleteSpace E] [CompleteSpace V]

/-- The trace of the compressed operator is the ambient trace with the translated
inclusion-retraction operator inserted. -/
theorem conjugateCompressionAlong_trace (T : V →L[ℂ] V) (hT : IsTraceClass T) (g : G) :
    IsTraceClass (conjugateCompressionAlong ρ i p T g) ∧
      operatorTrace (conjugateCompressionAlong ρ i p T g) =
        operatorTrace (T * (ρ g * (i.comp p) * ρ g⁻¹)) := by
  obtain ⟨h, -, htr⟩ :=
    operatorTraceCyclicity V E T (p.comp (ρ g⁻¹)) ((ρ g).comp i) hT
  exact ⟨by simpa only [conjugateCompressionAlong, ContinuousLinearMap.comp_assoc] using h,
    by simpa only [conjugateCompressionAlong, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc] using htr⟩

variable [MeasurableSpace G] [MeasurableMul G]

/-- On a measurable normal subgroup, a test supported in that subgroup integrates against
the constituent action after conjugating the test and compressing the ambient operator. -/
theorem conjugateCompressionAlong_integral
    (H : Subgroup G) [H.Normal] (hH : MeasurableSet (H : Set G))
    (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (σ : H →* (E →L[ℂ] E)) (hpi : ∀ x : E, p (i x) = x)
    (hi : ∀ (h : H) (x : E), ρ (h : G) (i x) = i (σ h x))
    (f : G → ℂ) (hf : ∀ g ∉ H, f g = 0) (T : V →L[ℂ] V)
    (hT : ∀ v : V, Integrable (fun g : G => f g • ρ g v) μ ∧
      T v = ∫ g : G, f g • ρ g v ∂μ) (g : G) (x : E) :
    Integrable (fun h : H => f (g * (h : G) * g⁻¹) • σ h x) (μ.comap Subtype.val) ∧
      conjugateCompressionAlong ρ i p T g x =
        ∫ h : H, f (g * (h : G) * g⁻¹) • σ h x ∂(μ.comap Subtype.val) := by
  let L : V →L[ℂ] E := p.comp (ρ g⁻¹)
  let F (k : G) : V := f k • ρ k (ρ g (i x))
  let Fc (k : G) : E := L (F (g * k * g⁻¹))
  have hF : Integrable F μ := (hT (ρ g (i x))).1
  have hFc : Integrable Fc μ :=
    L.integrable_comp ((hF.comp_mul_right g⁻¹).comp_mul_left g)
  have hvalue (h : H) : Fc (h : G) = f (g * (h : G) * g⁻¹) • σ h x := by
    have hact (k : G) : ρ g⁻¹ (ρ (g * k * g⁻¹) (ρ g (i x))) = ρ k (i x) := by
      change (ρ g⁻¹ * (ρ (g * k * g⁻¹) * ρ g)) (i x) = _
      simp only [← map_mul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    simp only [Fc, L, F, ContinuousLinearMap.comp_apply, map_smul, hact, hi, hpi]
  have hzero (k : G) (hk : k ∉ H) : Fc k = 0 := by
    have hk' : g * k * g⁻¹ ∉ H := by
      intro h
      have h' := (inferInstance : H.Normal).conj_mem _ h g⁻¹
      apply hk
      simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h'
    simp only [Fc, F, hf _ hk', zero_smul, map_zero]
  constructor
  · have hrest := hFc.restrict (s := (H : Set G))
    rw [← map_comap_subtype_coe hH] at hrest
    exact ((MeasurableEmbedding.subtype_coe hH).integrable_map_iff.mp hrest).congr
      (ae_of_all _ hvalue)
  · calc
      conjugateCompressionAlong ρ i p T g x = L (∫ k, F k ∂μ) :=
        congrArg L (hT (ρ g (i x))).2
      _ = ∫ k, L (F k) ∂μ := (L.integral_comp_comm hF).symm
      _ = ∫ k, Fc k ∂μ := by
        change (∫ k, L (F k) ∂μ) = ∫ k, L (F (g * k * g⁻¹)) ∂μ
        rw [integral_mul_left_eq_self (fun k => L (F (k * g⁻¹))) g,
          integral_mul_right_eq_self (fun k => L (F k)) g⁻¹]
      _ = ∫ k in (H : Set G), Fc k ∂μ := by
        have he : (H : Set G).indicator Fc = Fc := by
          funext k
          by_cases hk : k ∈ H
          · exact Set.indicator_of_mem hk _
          · rw [Set.indicator_of_notMem hk, hzero k hk]
        rw [← integral_indicator hH, he]
      _ = ∫ h : H, f (g * (h : G) * g⁻¹) • σ h x ∂(μ.comap Subtype.val) := by
        rw [← integral_subtype_comap hH]
        exact integral_congr_ae (ae_of_all _ hvalue)

end Langlands.RealReductive
