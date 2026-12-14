import Langlands.Covering.KazhdanPatterson.KPTraceGeometricComparison

/-! # Realizing prescribed functions as full central averages -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration
open scoped Classical NNReal ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Continuity, inverse central equivariance, and support compact modulo the centre. -/
def IsKPFullTest (ω : Subgroup.center G →* ℂˣ) (F : G → ℂ) : Prop :=
  Continuous F ∧ (∀ z : Subgroup.center G, ∀ g, F (z.val * g) = (ω z : ℂ)⁻¹ * F g) ∧
  ∃ S : Set G, IsCompact S ∧ ∀ g, F g ≠ 0 → ∃ z : Subgroup.center G, ∃ x ∈ S, g = z.val * x

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ω : Subgroup.center G →* ℂˣ} {F : G → ℂ}
  {A : Type*} [CommGroup A] [Finite A]

/-- A compactly supported representative can be chosen by multiplying by a
continuous weight invariant under a prescribed finite central group. -/
theorem IsKPFullTest.representative (hF : IsKPFullTest ω F) (μ : Measure (Subgroup.center G)) [μ.IsHaarMeasure]
    (i : A →* (Subgroup.center G)) :
    ∃ b : G → ℂ, Continuous b ∧ (∀ a g, b ((i a).val * g) = b g) ∧
      HasCompactSupport (fun g => b g * F g) ∧ centerAverage μ ω (fun g => b g * F g) = F := by
  let := Fintype.ofFinite A
  have hz : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hcomm (a b : Subgroup.center G) : a * b = b * a :=
    Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val)
  have : μ.IsMulRightInvariant := ⟨fun z => by
    change μ.map (fun x => x * z) = μ
    simp_rw [hcomm _ z, map_mul_left_eq_self]⟩
  obtain ⟨ρ, hc, hρ, hs⟩ := exists_continuous_isNormalizingFunction (Subgroup.center G) hz μ
  let w := fun g => ((ρ g : ℝ) : ℂ)
  have hw : Continuous w := by unfold w; fun_prop
  have hn (g : G) : (∫ z : Subgroup.center G, w (z.val * g) ∂μ) = 1 := by
    have hm : Measurable (fun z : Subgroup.center G => (ρ (z.val * g) : ℝ≥0∞)) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable
    have ht : ∀ᵐ z : Subgroup.center G ∂μ, (ρ (z.val * g) : ℝ≥0∞) < ∞ :=
      Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top
    have he := integral_toReal hm.aemeasurable ht
    change (∫ z : Subgroup.center G, (ρ (z.val * g) : ℝ) ∂μ) = (∫⁻ z : Subgroup.center G, (ρ (z.val * g) : ℝ≥0∞) ∂μ).toReal at he
    rw [show (∫⁻ z : Subgroup.center G, (ρ (z.val * g) : ℝ≥0∞) ∂μ) = 1 from hρ.lintegral_eq_one g,
      ENNReal.toReal_one] at he
    unfold w
    rw [integral_complex_ofReal, he, Complex.ofReal_one]
  let b := fun g => (Fintype.card A : ℂ)⁻¹ * ∑ a : A, w ((i a).val * g)
  refine ⟨b, continuous_const.mul (continuous_finsetSum _ fun _ _ => hw.comp
    (continuous_const.mul continuous_id)), ?_, ?_, ?_⟩
  · intro a g
    unfold b
    congr 1
    simp only [← mul_assoc, ← Subgroup.coe_mul, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight a) (fun d => w ((i d).val * g))
  · obtain ⟨S, hS, h⟩ := hF.2.2
    obtain ⟨T, hT, ht⟩ := hs S hS
    have hu : IsCompact (⋃ a : A, (Homeomorph.mulLeft (i a).val) ⁻¹' T) :=
      isCompact_iUnion fun a => (Homeomorph.mulLeft (i a).val).isCompact_preimage.mpr hT
    apply HasCompactSupport.of_support_subset_isCompact hu
    intro g hg
    obtain ⟨z, x, hx, rfl⟩ := h g (right_ne_zero_of_mul hg)
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hg))
    apply Set.mem_iUnion.mpr
    refine ⟨a, ?_⟩
    change (i a).val * (z.val * x) ∈ T
    rw [← mul_assoc, ← Subgroup.coe_mul]
    apply ht _ x hx
    intro hzero
    apply ha
    rw [← mul_assoc, ← Subgroup.coe_mul]
    unfold w
    rw [hzero]
    simp
  · funext g
    have he (z : Subgroup.center G) : b (z.val * g) * F (z.val * g) * (ω z : ℂ) = b (z.val * g) * F g := by
      rw [hF.2.1, mul_assoc, mul_right_comm (ω z : ℂ)⁻¹, inv_mul_cancel₀ (ω z).ne_zero, one_mul]
    unfold centerAverage
    simp_rw [he]
    rw [integral_mul_const]
    have hb (z : Subgroup.center G) : b (z.val * g) = (Fintype.card A : ℂ)⁻¹ *
        ∑ a : A, w (z.val * ((i a).val * g)) := by
      unfold b
      simp only [← mul_assoc, ← Subgroup.coe_mul, hcomm (i _)]
    simp_rw [hb]
    have hi (x : G) : Integrable (fun z : Subgroup.center G => w (z.val * x)) μ := by
      by_contra ht
      exact one_ne_zero ((hn x).symm.trans (integral_undef ht))
    rw [integral_const_mul, integral_finsetSum _ (fun a _ => hi _)]
    simp only [hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (show (Fintype.card A : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Any prescribed full test admits a compact representative and rational
cutoff when the rational centre has compact quotient. -/
theorem IsKPFullTest.realize (hF : IsKPFullTest ω F) (μ : Measure (Subgroup.center G)) [μ.IsHaarMeasure]
    (i : A →* (Subgroup.center G)) (Γ : Subgroup G) [DiscreteTopology Γ]
    (hω : Continuous ω) (ht : ∀ z : Subgroup.center G, z.val ∈ Γ → ω z = 1)
    {B : Set G} (hB : IsCompact B)
    (hr : ∀ z ∈ (Subgroup.center G), ∃ a ∈ Γ, a ∈ (Subgroup.center G) ∧ a * z ∈ B) :
    ∃ t : KPTraceCentralTest Γ, t.full = F ∧ t.μ = μ ∧ t.ω = ω ∧
      (∀ a g, t.f ((i a).val * g) = (ω (i a) : ℂ)⁻¹ * t.f g) ∧
      Function.support t.f ⊆ Function.support F := by
  obtain ⟨b, hb, hi, hc, he⟩ := hF.representative μ i
  obtain ⟨w, hw⟩ := exists_kpTraceRationalCutoff Γ hB hr
  refine ⟨⟨fun g => b g * F g, hb.mul hF.1, hc, ω, hω, ht, μ, inferInstance, inferInstance, w, hw⟩,
    he, rfl, rfl, ?_, fun _ hg => right_ne_zero_of_mul hg⟩
  intro a g
  change b _ * F _ = _ * (b g * F g)
  rw [hi, hF.2.1, mul_left_comm]

end Langlands.KazhdanPatterson
