import Langlands.Covering.KazhdanPatterson.KPJointRatioChart
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Normalizing functions on products of lattices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.QuotientIntegration
open scoped Classical NNReal ENNReal

section Unfold
variable {X Y Γ Δ : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Unfolding over a domain of mass one, allowing both additive and multiplicative actions. -/
structure UnitLatticeAveraging (μ : Measure X) (S : Set X) (T : Γ → X → X) : Prop where
  mass : μ S = 1
  measurable : ∀ a, Measurable (T a)
  unfold_integral : ∀ f : X → ℝ≥0∞, Measurable f →
    (∫⁻ x, f x ∂μ) = ∫⁻ x in S, ∑' a, f (T a x) ∂μ

variable {μ : Measure X} {ν : Measure Y} {S : Set X} {R : Set Y} {T : Γ → X → X} {U : Δ → Y → Y}

theorem unitLatticeAveraging_of_mul [Group Γ] [Countable Γ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    (h : IsFundamentalDomain Γ S μ) (hm : μ S = 1) :
    UnitLatticeAveraging μ S (fun a : Γ => (a • ·)) := by
  refine ⟨hm,measurable_const_smul,fun f hf => ?_⟩
  rw [h.lintegral_eq_tsum'',lintegral_tsum (f := fun a : Γ => fun x => f (a • x))
    (fun a : Γ => (hf.comp (measurable_const_smul a)).aemeasurable)]

theorem unitLatticeAveraging_of_add [AddGroup Γ] [Countable Γ] [AddAction Γ X]
    [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]
    (h : IsAddFundamentalDomain Γ S μ) (hm : μ S = 1) :
    UnitLatticeAveraging μ S (fun a : Γ => (a +ᵥ ·)) := by
  refine ⟨hm,measurable_const_vadd,fun f hf => ?_⟩
  rw [h.lintegral_eq_tsum'',lintegral_tsum (f := fun a : Γ => fun x => f (a +ᵥ x))
    (fun a : Γ => (hf.comp (measurable_const_vadd a)).aemeasurable)]

theorem UnitLatticeAveraging.integral_one [SFinite ν] [Countable Γ] [Countable Δ]
    (h : UnitLatticeAveraging μ S T) (k : UnitLatticeAveraging ν R U)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ x y, ∑' p : Γ × Δ, f (T p.1 x,U p.2 y) = 1) :
    (∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ) = 1 := by
  rw [h.unfold_integral _ hf.lintegral_prod_right']
  have he (x : X) : ∑' a, ∫⁻ y, f (T a x,y) ∂ν = 1 := by
    have hm (a : Γ) : Measurable (fun y => f (T a x,y)) := hf.comp measurable_prodMk_left
    simp_rw [fun a => k.unfold_integral _ (hm a)]
    rw [← lintegral_tsum (f := fun a y => ∑' b, f (T a x,U b y)) (fun a =>
      (show Measurable (fun y => ∑' b, f (T a x,U b y)) from
        Measurable.tsum (fun b => (hm a).comp (k.measurable b))).aemeasurable)]
    have he' (y : Y) : ∑' a, ∑' b, f (T a x, U b y) = 1 := by
      simpa only [ENNReal.tsum_prod'] using hs x y
    simp_rw [he']
    simp [k.mass]
  simp_rw [he]
  simp [h.mass]

theorem UnitLatticeAveraging.normalizer [SFinite ν] [Countable Γ] [Countable Δ]
    (h : UnitLatticeAveraging μ S T) (k : UnitLatticeAveraging ν R U)
    {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] {H : Subgroup G}
    {ρ : G → ℝ≥0∞} (hr : IsNormalizingFunction H Measure.count ρ)
    (e : Γ × Δ ≃ (↥H)) {p : X × Y → G} (hp : Measurable p)
    (he : ∀ a : Γ × Δ, ∀ x y, p (T a.1 x,U a.2 y) = (e a).val * p (x,y)) :
    (∫⁻ x, ∫⁻ y, ρ (p (x,y)) ∂ν ∂μ) = 1 := by
  apply h.integral_one k (hr.measurable.comp hp)
  intro x y
  simp only [Function.comp_apply,he]
  rw [e.tsum_eq (fun a => ρ (a.val * p (x,y)))]
  exact ((isNormalizingFunction_count_iff H ρ).mp hr).2 _

end Unfold

section Quotient
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [DiscreteTopology H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {ν : Measure (LeftQuotient H)}

/-- Measure a subset of a lattice quotient by weighting its preimage by a single
normalizing function on the group. -/
theorem exists_lattice_weight (h : IsCompatible H μ Measure.count ν) :
    ∃ ρ : G → ℝ≥0∞, IsNormalizingFunction H Measure.count ρ ∧
      ∀ A : Set (LeftQuotient H), MeasurableSet A →
        ν A = ∫⁻ g, (leftQuotientMap H ⁻¹' A).indicator ρ g ∂μ := by
  have hc : IsClosed (H : Set G) := Subgroup.isClosed_of_discreteTopology
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure H) :=
    ⟨fun A hA => count_apply_lt_top.mpr hA.finite_of_discrete⟩
  have : (Measure.count : Measure H).IsOpenPosMeasure := ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  obtain ⟨ρ,_,hr,_⟩ := exists_continuous_isNormalizingFunction H hc Measure.count
  have hp : Measurable (leftQuotientMap H) := (leftQuotient_isOpenQuotientMap H).continuous.measurable
  refine ⟨_,hr,fun A hA => ?_⟩
  rw [h.eq_map_withDensity hc hr,Measure.map_apply hp hA,withDensity_apply _ (hp hA),
    lintegral_indicator (hp hA)]

end Quotient
end Langlands.KazhdanPatterson.RankTwoMoments
