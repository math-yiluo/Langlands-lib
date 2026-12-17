import Langlands.Covering.KazhdanPatterson.KPTraceIrreduciblePowers
import Langlands.Representation.Archimedean.UnitaryCoefficientClosure
import Langlands.Representation.Whittaker.BruhatHaarMeasureProof
import Langlands.Analysis.CompactCharacterTrace

/-! # A rank-one criterion for smoothing tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Archimedean
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace

variable {G : Type} [Group G]

section Operators
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H)) (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
  (hi : IsTopologicallyIrreducible π) (T : H →L[ℂ] H)

include hu hi in
private theorem extend_commutation (A : H →L[ℂ] H)
    (h : ∀ g, T * π g * T * A * T = T * A * T * π g * T) (B : H →L[ℂ] H) :
    T * B * T * A * T = T * A * T * B * T := by
  ext1 x
  have hb := mem_coefficientClosure_of_irreducible π hu hi B
  have he := sum_smul_apply_eq_zero_of_mem_coefficientClosure π hb
    (fun i : Bool => if i then (1 : ℂ) else -1)
    (fun i => if i then T else T * A * T)
    (fun i => if i then T (A (T x)) else T x)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero, mul_apply_eq_comp] at he
  exact he (fun g => DFunLike.congr_fun (h g) x)

include hu hi in
/-- If inserting two group operators between three copies of `T` is symmetric
in the two insertions, the image of `T` lies in a line. -/
theorem range_le_span_of_symmetric_insertions
    (h : ∀ g k, T * π g * T * π k * T = T * π k * T * π g * T) :
    ∃ u : H, ∀ x, T x ∈ Submodule.span ℂ {u} := by
  by_cases hz : ∀ x, T x = 0
  · exact ⟨0, fun x => by rw [hz]; exact Submodule.zero_mem _⟩
  push Not at hz
  obtain ⟨v,hv⟩ := hz
  have hs (A B : H →L[ℂ] H) : T * B * T * A * T = T * A * T * B * T :=
    extend_commutation π hu hi T A (fun g =>
      extend_commutation π hu hi T (π g) (fun k => h k g) A |>.symm) B
  let L := innerSL ℂ (T v)
  have hn : L (T v) ≠ 0 := mt inner_self_eq_zero.mp hv
  refine ⟨T v, fun x => ?_⟩
  have he := DFunLike.congr_fun (hs (L.smulRight v) (L.smulRight x)) v
  simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, map_smul] at he
  apply Submodule.mem_span_singleton.mpr
  exact ⟨(L (T v))⁻¹ * L (T x), by
    rw [mul_smul, ← smul_right_inj hn, smul_inv_smul₀ hn]
    exact (smul_right_inj hn).mp he.symm⟩
end Operators

variable [TopologicalSpace G]

/-- A continuous anti-involution fixes the test and preserves each double
coset for the right and left translation symmetries used in its integral. -/
def HasSphericalSymmetry (f : G → ℂ) : Prop :=
  ∃ τ : G ≃ₜ G, (∀ x y, τ (x*y) = τ y * τ x) ∧ (∀ x, τ (τ x) = x) ∧
    (∀ x, f (τ x) = f x) ∧ ∀ x, ∃ a b : G, τ x = a * x * b ∧
      (∀ y, f (y * a) = f y) ∧ ∀ y, f (b * y) = f y

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {f : G → ℂ}

/-- The integrated test has rank at most one on each irreducible unitary action. -/
theorem HasSphericalSymmetry.smoothing (h : HasSphericalSymmetry f) (hf : Integrable f μ) :
    KPTraceSmoothing μ f := by
  intro H _ _ _ π hn hc hi
  have hu (g : G) (x y : H) : ⟪π g x, π g y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hn g) x y
  have hm (x : H) : AEStronglyMeasurable (fun g => π g x) μ := (hc x).aestronglyMeasurable
  have hint := isometricActionIntegrand_integrable μ π hn hm f hf
  let T := integratedIsometricAction μ π hn hm f hf
  have ht (x : H) : T x = ∫ g, f g • π g x ∂μ := rfl
  refine ⟨T,?_,ht⟩
  obtain ⟨τ,hτ,hiτ,hfτ,hmove⟩ := h
  have hp : MeasurePreserving τ μ μ := ⟨τ.continuous.measurable,
    Whittaker.map_eq_self_of_antiInvolution τ hτ hiτ μ⟩
  have hrev (g : G) : T * π (τ g) * T = T * π g * T := by
    obtain ⟨a,b,he,ha,hb⟩ := hmove g
    have h₁ : T * π a = T := by
      ext1 x
      change T (π a x) = T x
      rw [ht,ht, ← integral_mul_right_eq_self (μ := μ) (fun y => f y • π y x) a]
      simp only [ha,map_mul,mul_apply_eq_comp]
    have h₂ : π b * T = T := by
      ext1 x
      change π b (T x) = T x
      rw [ht, ← (π b).integral_comp_comm (hint x),
        ← integral_mul_left_eq_self (μ := μ) (fun y => f y • π y x) b]
      simp only [hb,map_mul,mul_apply_eq_comp,map_smul]
    rw [he,map_mul,map_mul, ← mul_assoc, ← mul_assoc, h₁,mul_assoc _ (π b),h₂]
  have hform (g k : G) (x : H) : (T * π g * T * π k * T) x =
      ∫ z, f z • (T * π (g * z * k) * T) x ∂μ := by
    change (T * π g) (T (π k (T x))) = _
    rw [ht (π k (T x)), ← (T * π g).integral_comp_comm (hint _)]
    simp only [map_mul,mul_apply_eq_comp,map_smul]
  have hcomm (g k : G) : T * π g * T * π k * T = T * π k * T * π g * T := by
    calc
      _ = T * π (τ k) * T * π (τ g) * T := by
        ext1 x
        rw [hform,hform, ← hp.integral_comp τ.measurableEmbedding
          (fun z => f z • (T * π (τ k * z * τ g) * T) x)]
        apply integral_congr_ae
        filter_upwards with z
        rw [hfτ, mul_assoc (τ k), ← hτ, ← hτ, hrev]
      _ = _ := by
        rw [hrev, mul_assoc _ _ T, mul_assoc (T * π k), ← mul_assoc T (π (τ g)), hrev,
          ← mul_assoc, ← mul_assoc]
  obtain ⟨u,hu'⟩ := range_le_span_of_symmetric_insertions π hu hi T hcomm
  exact isTraceClass_of_range_le (Submodule.span ℂ {u}) T hu'

end Langlands.KazhdanPatterson
