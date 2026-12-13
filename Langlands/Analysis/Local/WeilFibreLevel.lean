import Langlands.Analysis.Local.WeilFibreKernel

/-! # Equivariance of fibre measures under level translation -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

section Conjugation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation in the direction relevant for right translation by `k`. -/
def kernelRightConj (J : Subgroup G) [J.Normal] (k : G) : J ≃ₜ* J where
  toFun j := ⟨k⁻¹ * j.val * k, Subgroup.Normal.conj_mem' inferInstance _ j.property k⟩
  invFun j := ⟨k * j.val * k⁻¹, Subgroup.Normal.conj_mem inferInstance _ j.property k⟩
  left_inv j := Subtype.ext (by change k * (k⁻¹ * j.val * k) * k⁻¹ = j.val; group)
  right_inv j := Subtype.ext (by change k⁻¹ * (k * j.val * k⁻¹) * k = j.val; group)
  map_mul' i j := Subtype.ext (by
    change k⁻¹ * (i.val * j.val) * k = k⁻¹ * i.val * k * (k⁻¹ * j.val * k)
    group)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A level element preserves kernel Haar normalized on the level intersection. -/
theorem measurePreserving_kernelRightConj [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (J : Subgroup G) [J.Normal] [LocallyCompactSpace J]
    (μ : Measure J) [μ.IsHaarMeasure] (K : OpenSubgroup G)
    (hK : μ (K.toSubgroup.subgroupOf J : Set J) = 1) {k : G} (hk : k ∈ K) :
    MeasurePreserving (kernelRightConj J k) μ μ := by
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set G)
  let e := kernelRightConj J k
  have hm : Measurable e := e.continuous.measurable
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  let U := (K.toSubgroup.subgroupOf J : Set J)
  have hU : e ⁻¹' U = U := by
    ext j
    change k⁻¹ * j.val * k ∈ K.toSubgroup ↔ j.val ∈ K.toSubgroup
    rw [K.mul_mem_cancel_right hk, K.mul_mem_cancel_left (K.inv_mem hk)]
  have h := isMulLeftInvariant_eq_smul (μ.map e) μ
  have he := congrArg (fun m : Measure J => m U) h
  have hUm : MeasurableSet U := K.isOpen.measurableSet.preimage measurable_subtype_coe
  change μ.map e U = (haarScalarFactor (μ.map e) μ : ℝ≥0∞) * μ U at he
  rw [Measure.map_apply hm hUm, hU, show μ U = 1 from hK, mul_one] at he
  have h1 := ENNReal.coe_eq_one.mp he.symm
  exact ⟨hm, h.trans (by rw [h1, one_smul])⟩

end Conjugation

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (q : G →* D) (J T : Subgroup G) (R : G → Subgroup J)
  [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  [MeasurableSpace (LeftQuotient (T.map q))] [BorelSpace (LeftQuotient (T.map q))]
  [MeasurableSpace (LeftQuotient (J.subgroupOf T))] [BorelSpace (LeftQuotient (J.subgroupOf T))]
  [∀ g, MeasurableSpace (LeftQuotient (R g))] [∀ g, BorelSpace (LeftQuotient (R g))]
  (ι : ∀ g, LeftQuotient (R g) → LeftQuotient T)
  (μG : Measure G) (μD : Measure D) (μJ : Measure J) (μT : Measure T)
  (μY : Measure (T.map q)) (μS : Measure (J.subgroupOf T))
  (ν : Measure (LeftQuotient T)) (β : Measure (LeftQuotient (T.map q)))
  (ω : ∀ g, Measure (LeftQuotient (R g)))
  [μJ.IsMulRightInvariant] [μS.IsMulRightInvariant]
  [μT.IsMulRightInvariant] [μY.IsMulRightInvariant]
variable {q J T R ι μG μD μJ μT μY μS ν β ω}
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μD.IsHaarMeasure]
  [μJ.IsHaarMeasure] [μT.IsHaarMeasure] [μY.IsHaarMeasure] [μS.IsHaarMeasure]
  (M : IsWeilFibration q J T R ι μG μD μJ μT μY μS ν β ω)
  (l : LeftQuotient (T.map q) → G) (hl : ∀ b, leftQuotientMap _ (q (l b)) = b)

open ProbabilityTheory
open scoped ProbabilityTheory

include M

omit [BorelSpace (LeftQuotient (T.map q))] in
/-- Translating the test function is equivalent to translating the lift.
The identity holds pointwise on the base. -/
theorem IsWeilFibration.lintegral_mul_level (K : OpenSubgroup G)
    (hK : μJ (K.toSubgroup.subgroupOf J : Set J) = 1) (g : G) {k : G} (hk : k ∈ K)
    {u : LeftQuotient T → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ z, u (rightTranslate T k (ι g z)) ∂ω g = ∫⁻ z, u (ι (g * k) z) ∂ω (g * k) := by
  have hJ : IsClosed (J : Set G) := M.ker.symm ▸ (show IsClosed (q.ker : Set G) from
    isClosed_singleton.preimage M.continuous)
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : J.Normal := M.ker.symm ▸ (show q.ker.Normal from inferInstance)
  have he := measurePreserving_kernelRightConj J μJ K hK hk
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction T M.closedT μT
  let f (x : G) : ℝ≥0∞ := u (leftQuotientMap T x) * ρ x
  have hf : Measurable f := (hu.comp (leftQuotient_isOpenQuotientMap T).continuous.measurable).mul
    hρ.measurable
  have huf (x : G) : u (leftQuotientMap T x) = ∫⁻ t : T, f (t.val * x) ∂μT := by
    have hm : Measurable fun t : T => (ρ (t.val * x) : ℝ≥0∞) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const x).measurable
    simp_rw [f, leftQuotientMap_subgroup_mul]
    rw [lintegral_const_mul _ hm, hρ.lintegral_eq_one, mul_one]
  obtain ⟨a, -, haf, -⟩ := M.projection.exists_lintegral_right hJ hf
  have huf' (x : G) : (u ∘ rightTranslate T k) (leftQuotientMap T x) =
      ∫⁻ t : T, f (t.val * x * k) ∂μT := by
    change u (leftQuotientMap T (x * k)) = _
    simp_rw [huf, mul_assoc]
  have haf' (x : G) : a (q x * q k) = ∫⁻ j : J, f (x * j.val * k) ∂μJ := by
    rw [← map_mul, haf]
    have hm : Measurable (fun j : J => f (x * k * j.val)) :=
      hf.comp (continuous_const.mul continuous_subtype_val).measurable
    calc
      _ = ∫⁻ j : J, f (x * k * j.val) ∂μJ.map (kernelRightConj J k) := by rw [he.map_eq]
      _ = _ := by
        rw [lintegral_map hm he.measurable]
        refine lintegral_congr fun j => ?_
        change f (x * k * (k⁻¹ * j.val * k)) = _
        congr 1
        group
  refine (M.lintegral_fibre g (f := fun x => f (x * k)) (hf.comp (measurable_mul_const k))
    huf' (a := fun d => a (d * q k)) haf').trans ?_
  rw [M.lintegral_fibre (g * k) hf huf haf, map_mul]
  simp only [mul_assoc]

include l hl

/-- Translation by a level element carries the whole measure on a fibre to
the one over the translated scalar class. -/
theorem IsWeilFibration.kernel_mul_level (K : OpenSubgroup G)
    (hK : μJ (K.toSubgroup.subgroupOf J : Set J) = 1) (g : G) {k : G} (hk : k ∈ K) :
    MeasurePreserving (rightTranslate T k)
      (M.kernel l hl (leftQuotientMap _ (q g))) (M.kernel l hl (leftQuotientMap _ (q (g * k)))) := by
  have hm := (rightTranslate T k).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  have hu : Measurable (s.indicator (1 : LeftQuotient T → ℝ≥0∞)) := measurable_one.indicator hs
  have hut : Measurable (fun x => s.indicator (1 : LeftQuotient T → ℝ≥0∞) (rightTranslate T k x)) := hu.comp hm
  rw [M.kernel_mk, M.kernel_mk, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map hu hm, lintegral_map hut (M.continuous_inclusion g).measurable,
    lintegral_map hu (M.continuous_inclusion (g * k)).measurable]
  exact M.lintegral_mul_level K hK g hk hu

end Langlands.QuotientIntegration
