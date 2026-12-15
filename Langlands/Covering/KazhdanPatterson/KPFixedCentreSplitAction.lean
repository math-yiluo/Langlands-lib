import Langlands.Covering.KazhdanPatterson.KPFixedCentreCutAction
import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedTensor
import Langlands.Covering.KazhdanPatterson.KPCoefficientScalarMeasure
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # Action of a normalized split average in open subgroup coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory
open private exists_haar_restrict_range from Langlands.Covering.KazhdanPatterson.KPCoefficientScalarMeasure

variable {G P M E D : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (e : G ≃ₜ* P × M) (α : Measure P) [α.IsHaarMeasure] (μ : Measure M) [μ.IsHaarMeasure]
  (β : D →* G) (δ : Measure D) [δ.IsHaarMeasure]
  {Γ : Subgroup M} (t : KPTraceCentralTest Γ)

/-- The factor taking a product integral to the action of the cutoff test.
Here `η` is normalized by pushforward to the open range of the coordinates. -/
def kpSplitActionScale (η : Measure G) [η.IsHaarMeasure] (c : ℂ) : ℂ :=
  t.cutScalar t.ω * ((Measure.haarScalarFactor ((α.prod μ).map e.symm) η : ℝ) : ℂ) * c⁻¹

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P] in
theorem kpSplitActionScale_ne_zero [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]
    [t.μ.IsHaarMeasure] (η : Measure G) [η.IsHaarMeasure] {c : ℂ} (hc : c ≠ 0) :
    kpSplitActionScale e α μ t η c ≠ 0 := by
  have := e.symm.isHaarMeasure_map (α.prod μ)
  have hs := Measure.haarScalarFactor_pos_of_isHaarMeasure ((α.prod μ).map e.symm) η
  have hd : IsDiscrete ((Γ.subgroupOf (Subgroup.center M)) : Set (Subgroup.center M)) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  have : SecondCountableTopology (Subgroup.center M) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hZ : IsClosed (Subgroup.center M : Set M) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center M) := hZ.locallyCompactSpace
  have hv := t.cutoff.volume_pos t.μ hd (NeZero.ne _)
  rw [kpSplitActionScale, t.cutScalar_self, t.cutoff.volume t.μ hd]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hv.ne') (by exact_mod_cast hs.ne'))
    (inv_ne_zero hc)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space M] in
/-- The diagonal scale is common to all tests with the same central measure. -/
theorem kpSplitActionScale_congr [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]
    (η : Measure G) [η.IsHaarMeasure] (c : ℂ) (s : KPTraceCentralTest Γ) (hm : t.μ = s.μ) :
    kpSplitActionScale e α μ t η c = kpSplitActionScale e α μ s η c := by
  have : SecondCountableTopology (Subgroup.center M) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hd : IsDiscrete ((Γ.subgroupOf (Subgroup.center M)) : Set (Subgroup.center M)) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  let := s.invariant
  let := s.finite
  rw [kpSplitActionScale, kpSplitActionScale, t.cutScalar_self, s.cutScalar_self, hm,
    t.cutoff.volume s.μ hd, s.cutoff.volume s.μ hd]

theorem exists_kpOpenRangeHaar (hb : Continuous β) (ho : IsOpenMap β)
    (hf : (β.ker : Set D).Finite) :
    ∃ η : Measure G, η.IsHaarMeasure ∧ η.restrict (β.range : Set G) = δ.map β := by
  apply exists_haar_restrict_range β ho _ δ
  have hr : IsOpenMap β.rangeRestrict := by
    intro U hU
    have h : β.rangeRestrict '' U = Subtype.val ⁻¹' (β '' U) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [← Subtype.val_inj]
      rfl
    rw [h]
    exact (ho _ hU).preimage continuous_subtype_val
  exact Global.isProperMap_groupHom_of_finiteKernel (hb.subtype_mk _) hr
    β.rangeRestrict_surjective (hf.subset fun x hx => congrArg Subtype.val hx)

omit [T2Space G] [T2Space P] [IsTopologicalGroup D] [δ.IsHaarMeasure] in
/-- Integrate a test supported on the open image of `β` using its pullback.
The representation acts through the second factor and has character `t.ω`. -/
theorem KPTraceCentralTest.integral_normalizedSplit (η : Measure G) [η.IsHaarMeasure]
    (hb : Continuous β) (hη : η.restrict (β.range : Set G) = δ.map β)
    (c : ℂ) {k : G → ℂ} (hk : Continuous k) (hK : HasCompactSupport k)
    (hz : ∀ g, g ∉ β.range → k g = 0) (ht : t.f = kpTraceNormalizedSplit e α c k)
    (F : M → E) (hF : Continuous F)
    (he : ∀ z : Subgroup.center M, ∀ g, F (z.val * g) = (t.ω z : ℂ) • F g) :
    (∫ g, t.cut g • F g ∂μ) = kpSplitActionScale e α μ t η c •
      ∫ x, k (β x) • F (e (β x)).2 ∂δ := by
  have hL : Continuous (fun g => k g • F (e g).2) := hk.smul (hF.comp e.continuous.snd)
  have hmap : (∫ g, k g • F (e g).2 ∂η) = ∫ x, k (β x) • F (e (β x)).2 ∂δ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (β.range : Set G)) (fun g hg => by rw [hz g hg, zero_smul]), hη,
      integral_map hb.measurable.aemeasurable hL.aestronglyMeasurable]
  rw [t.integral_cut_smul μ hF he, ht, kpTraceNormalizedSplit,
    kpTraceSplitAverage_integral e η α μ (fun y => c⁻¹ * k y) (continuous_const.mul hk) hK.mul_left F hF,
    ← hmap, kpSplitActionScale, mul_smul, mul_smul]
  simp_rw [mul_smul, integral_smul, Complex.coe_smul]
  rfl

end Langlands.KazhdanPatterson
