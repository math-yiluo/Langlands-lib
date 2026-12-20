import Langlands.Covering.KazhdanPatterson.KPTraceSimpleSpectrum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Symmetry of products of translates by the Gelfand trick -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
  (π : G →* (H →L[ℂ] H)) (T : H →L[ℂ] H) (f : G → ℂ)

omit [MeasurableMul G] [IsMulLeftInvariant μ] [IsMulRightInvariant μ] in
private theorem translated_integral
    (hi : ∀ v, Integrable (fun x => f x • π x v) μ)
    (ht : ∀ v, T v = ∫ x, f x • π x v ∂μ) (g h : G) (v : H) :
    T (π g (T (π h (T v)))) = ∫ x, f x • T (π (g*x*h) (T v)) ∂μ := by
  let B := T.comp (π g)
  change B (T (π h (T v))) = _
  rw [ht (π h (T v)), ← B.integral_comp_comm (hi (π h (T v)))]
  simp only [B, map_smul, ContinuousLinearMap.comp_apply, map_mul, mul_apply_eq_comp]

/-- A measure-preserving anti-automorphism that preserves every double coset
forces the required symmetry for any bi-invariant kernel. -/
def KPTraceGelfandStatement : Prop :=
  ∀ {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    (π : G →* (H →L[ℂ] H)) (T : H →L[ℂ] H) (f : G → ℂ) (K : Subgroup G) (τ : G ≃ᵐ G),
  MeasurePreserving τ μ μ → (∀ g h, τ (g*h) = τ h * τ g) →
  (∀ g, ∃ k ∈ K, ∃ l ∈ K, τ g = k * g * l) →
  (∀ k ∈ K, ∀ x, f (k*x) = f x ∧ f (x*k) = f x) →
  (∀ v, Integrable (fun x => f x • π x v) μ) →
  (∀ v, T v = ∫ x, f x • π x v ∂μ) → KPTraceSymmetricProducts π T

theorem kpTraceGelfand : KPTraceGelfandStatement := by
  intro G H _ _ _ _ _ _ μ _ _ π T f K τ hm hτ hd hf hi ht
  have hl (k : G) (hk : k ∈ K) (v : H) : π k (T v) = T v := by
    rw [ht v, ← (π k).integral_comp_comm (hi v)]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ) (fun x => f x • π x v) k)
    apply integral_congr_ae
    filter_upwards with x
    rw [(hf k hk x).1, map_smul, map_mul, mul_apply_eq_comp]
  have hr (k : G) (hk : k ∈ K) (v : H) : T (π k v) = T v := by
    rw [ht (π k v), ht v]
    refine Eq.trans ?_ (integral_mul_right_eq_self (μ := μ) (fun x => f x • π x v) k)
    apply integral_congr_ae
    filter_upwards with x
    rw [(hf k hk x).2, map_mul, mul_apply_eq_comp]
  have hft (g : G) : f (τ g) = f g := by
    obtain ⟨k,hk,l,hl',he⟩ := hd g
    rw [he, (hf l hl' _).2, (hf k hk _).1]
  have hs (g : G) (v : H) : T (π (τ g) (T v)) = T (π g (T v)) := by
    obtain ⟨k,hk,l,hl',he⟩ := hd g
    rw [he, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hl l hl',hr k hk]
  intro g h v
  rw [← hs g (π h (T v)), ← hs h v, translated_integral μ π T f hi ht,
    translated_integral μ π T f hi ht h g]
  rw [← hm.integral_comp' (fun x => f x • T (π (τ g*x*τ h) (T v)))]
  apply integral_congr_ae
  filter_upwards with x
  rw [hft, mul_assoc (τ g), ← hτ, ← hτ, hs]

end Langlands.KazhdanPatterson
