import Langlands.Analysis.Local.WeilFibreAverage
import Langlands.Analysis.Local.QuotientTopology

/-! # Disintegration of a homogeneous space over an abelian quotient -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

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

/-- The projections from `G` and `T` and their compatible orbit measures,
with the kernel measure in `T` transported to the stabilizer at each lift. -/
structure IsWeilFibration : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  ker : J = q.ker
  closedT : IsClosed (T : Set G)
  closedY : IsClosed (T.map q : Set D)
  ambient : IsCompatible T μG μT ν
  base : IsCompatible (T.map q) μD μY β
  projection : IsWeilProjection q J μG μD μJ
  restriction : IsWeilProjection (q.subgroupMap T) (J.subgroupOf T) μT μY μS
  inclusion : ∀ g j, ι g (leftQuotientMap (R g) j) = leftQuotientMap T (g * j.val)
  closedR : ∀ g, IsClosed (R g : Set J)
  fibre : ∀ g, ∃ (μR : Measure (R g)) (_ : μR.IsHaarMeasure) (_ : μR.IsMulRightInvariant)
      (e : J.subgroupOf T ≃ₜ* R g),
      (∀ s, (e s).val.val = g⁻¹ * s.val.val * g) ∧ MeasurePreserving e μS μR ∧
      IsCompatible (R g) μJ μR (ω g)

variable {q J T R ι μG μD μJ μT μY μS ν β ω}
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μD.IsHaarMeasure]
  [μJ.IsHaarMeasure] [μT.IsHaarMeasure] [μY.IsHaarMeasure] [μS.IsHaarMeasure]
  (M : IsWeilFibration q J T R ι μG μD μJ μT μY μS ν β ω)

include M

omit [BorelSpace (LeftQuotient J)] [BorelSpace (LeftQuotient T)]
  [BorelSpace (LeftQuotient (T.map q))] [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  [μD.IsHaarMeasure] in
/-- For an ambient test function with known averages on `T` and `J`, the
fibre integral of its `T`-average is the image-group average of its `J`-average. -/
theorem IsWeilFibration.lintegral_fibre (g : G) {f : G → ℝ≥0∞} (hf : Measurable f)
    {u : LeftQuotient T → ℝ≥0∞} (hu : ∀ x, u (leftQuotientMap T x) = ∫⁻ t : T, f (t.val * x) ∂μT)
    {a : D → ℝ≥0∞} (ha : ∀ x, a (q x) = ∫⁻ j : J, f (x * j.val) ∂μJ) :
    ∫⁻ z, u (ι g z) ∂ω g = ∫⁻ y : T.map q, a (y.val * q g) ∂μY := by
  have hJ : IsClosed (J : Set G) := M.ker.symm ▸ (show IsClosed (q.ker : Set G) from
    isClosed_singleton.preimage M.continuous)
  have hS : IsClosed (J.subgroupOf T : Set T) := hJ.preimage continuous_subtype_val
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : LocallyCompactSpace T := M.closedT.locallyCompactSpace
  have : LocallyCompactSpace (T.map q) := M.closedY.locallyCompactSpace
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set G)
  have : SecondCountableTopology T := TopologicalSpace.Subtype.secondCountableTopology (T : Set G)
  have : SecondCountableTopology (T.map q) :=
    TopologicalSpace.Subtype.secondCountableTopology (T.map q : Set D)
  obtain ⟨μR, _, _, e, he, hm, hc⟩ := M.fibre g
  let F (t : T) (j : J) := f (t.val * (g * j.val))
  apply IsBalancedAverage.lintegral_eq M.restriction hS (q.subgroupMap_surjective T)
    hc (M.closedR g) hm (F := F) (u := u ∘ ι g) (v := fun y => a (y.val * q g))
  constructor
  · exact hf.comp (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).measurable)
  · intro t s j
    dsimp only [F, Subgroup.coe_mul]
    rw [he]
    congr 1
    group
  · intro j
    rw [Function.comp_apply, M.inclusion, hu]
  · intro t
    change a (q t.val * q g) = _
    rw [← map_mul, ha]
    simp only [F, mul_assoc]

/-- A measurable scalar average valid at every representative, with equality
of the outer integrals. -/
theorem IsWeilFibration.exists_lintegral (u : LeftQuotient T → ℝ≥0∞) (hu : Measurable u) :
    ∃ b : LeftQuotient (T.map q) → ℝ≥0∞, Measurable b ∧
      (∀ g, b (leftQuotientMap _ (q g)) = ∫⁻ z, u (ι g z) ∂ω g) ∧
      (∫⁻ x, u x ∂ν) = ∫⁻ y, b y ∂β := by
  have hJ : IsClosed (J : Set G) := M.ker.symm ▸ (show IsClosed (q.ker : Set G) from
    isClosed_singleton.preimage M.continuous)
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction T M.closedT μT
  let f (x : G) : ℝ≥0∞ := u (leftQuotientMap T x) * ρ x
  have hf : Measurable f := (hu.comp (leftQuotient_isOpenQuotientMap T).continuous.measurable).mul
    hρ.measurable
  have huf (x : G) : u (leftQuotientMap T x) = ∫⁻ t : T, f (t.val * x) ∂μT := by
    have hm : Measurable fun t : T => (ρ (t.val * x) : ℝ≥0∞) :=
      hρ.measurable.comp (continuous_subtype_val.mul_const x).measurable
    simp_rw [f, leftQuotientMap_subgroup_mul]
    rw [lintegral_const_mul _ hm, hρ.lintegral_eq_one, mul_one]
  obtain ⟨a, ha, haf, hi⟩ := M.projection.exists_lintegral_right hJ hf
  have : LocallyCompactSpace (T.map q) := M.closedY.locallyCompactSpace
  have : SecondCountableTopology (T.map q) :=
    TopologicalSpace.Subtype.secondCountableTopology (T.map q : Set D)
  refine ⟨quotientAverageENNReal (T.map q) μY a, ?_,
    fun g => (M.lintegral_fibre g hf huf haf).symm, ?_⟩
  · apply (measurable_quotient_iff _ M.closedY _).mpr
    change Measurable (fun d : D => ∫⁻ y : T.map q, a (y.val * d) ∂μY)
    exact Measurable.lintegral_prod_right (ha.comp
      ((continuous_subtype_val.comp continuous_snd).mul continuous_fst).measurable)
  · exact (M.ambient.lintegral_eq_lintegral_mul_comp M.closedT hρ hu).trans
      (hi.trans (M.base.lintegral_eq_lintegral_quotientAverageENNReal M.closedY a ha))

omit [BorelSpace (LeftQuotient J)] [BorelSpace (LeftQuotient T)]
  [BorelSpace (LeftQuotient (T.map q))] [BorelSpace (LeftQuotient (J.subgroupOf T))]
  [∀ g, BorelSpace (LeftQuotient (R g))] [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  [μD.IsHaarMeasure] [μT.IsHaarMeasure] [μY.IsHaarMeasure] [μJ.IsHaarMeasure]
  [μS.IsHaarMeasure] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] in
/-- Continuity of the map from the fibre quotient. -/
theorem IsWeilFibration.continuous_inclusion (g : G) : Continuous (ι g) := by
  apply (leftQuotient_isOpenQuotientMap (R g)).isQuotientMap.continuous_iff.mpr
  rw [show ι g ∘ leftQuotientMap (R g) = fun j => leftQuotientMap T (g * j.val) from
    funext (M.inclusion g)]
  exact (leftQuotient_isOpenQuotientMap T).continuous.comp
    (continuous_const.mul continuous_subtype_val)

omit [BorelSpace (LeftQuotient J)] [BorelSpace (LeftQuotient T)]
  [BorelSpace (LeftQuotient (T.map q))] [BorelSpace (LeftQuotient (J.subgroupOf T))]
  [∀ g, BorelSpace (LeftQuotient (R g))] [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  [μD.IsHaarMeasure] [μT.IsHaarMeasure] [μY.IsHaarMeasure] [μJ.IsHaarMeasure]
  [μS.IsHaarMeasure] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace D] [SecondCountableTopology D] in
/-- The preimage of a compact set of ambient cosets is compact in each fibre. -/
theorem IsWeilFibration.isCompact_preimage (g : G) {K : Set (LeftQuotient T)} (hK : IsCompact K) :
    IsCompact (ι g ⁻¹' K) := by
  have : T2Space (LeftQuotient T) := leftQuotient_t2Space T M.closedT
  have : LocallyCompactSpace T := M.closedT.locallyCompactSpace
  have hJ : IsClosed (J : Set G) := M.ker.symm ▸ (show IsClosed (q.ker : Set G) from
    isClosed_singleton.preimage M.continuous)
  have hS : IsClosed (J.subgroupOf T : Set T) := hJ.preimage continuous_subtype_val
  obtain ⟨C, hC, hCK⟩ := leftQuotient_exists_isCompact_image T M.closedT hK
  obtain ⟨_, e, -, he, -⟩ := M.restriction
  let B : Set (T.map q) := Subtype.val ⁻¹' ((fun c => q g * (q c)⁻¹) '' C)
  have hB : IsCompact B := M.closedY.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hC.image (continuous_const.mul M.continuous.inv))
  obtain ⟨L, hL, hLe⟩ := leftQuotient_exists_isCompact_image _ hS (hB.image e.symm.continuous)
  let U := (fun z : T × G => g⁻¹ * z.1.val * z.2) '' (L ×ˢ C)
  have hU : IsCompact U := (hL.prod hC).image (by fun_prop)
  have hV : IsCompact (leftQuotientMap (R g) '' (Subtype.val ⁻¹' U)) :=
    (hJ.isClosedEmbedding_subtypeVal.isCompact_preimage hU).image
      (leftQuotient_isOpenQuotientMap (R g)).continuous
  refine hV.of_isClosed_subset (hK.isClosed.preimage (M.continuous_inclusion g)) ?_
  intro z hz
  obtain ⟨j, rfl⟩ := (leftQuotient_isOpenQuotientMap (R g)).surjective z
  rw [Set.mem_preimage, M.inclusion, ← hCK] at hz
  obtain ⟨c, hc, heq⟩ := hz
  let t : T := ⟨g * j.val * c⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact heq)⟩
  have hj : q j.val = 1 := (show j.val ∈ q.ker from M.ker ▸ j.property)
  have ht : q.subgroupMap T t ∈ B := by
    refine ⟨c, hc, ?_⟩
    change q g * (q c)⁻¹ = q (g * j.val * c⁻¹)
    rw [map_mul, map_inv, map_mul, hj, mul_one]
  have htl : leftQuotientMap (J.subgroupOf T) t ∈ leftQuotientMap (J.subgroupOf T) '' L := by
    rw [hLe]
    exact ⟨_, ht, by rw [← he, e.symm_apply_apply]⟩
  obtain ⟨l, hl, hlt⟩ := htl
  let s : J.subgroupOf T := ⟨l * t⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hlt.symm)⟩
  obtain ⟨_, _, _, d, hd, -, -⟩ := M.fibre g
  refine ⟨(d s).val * j, ⟨(l,c), ⟨hl, hc⟩, ?_⟩, leftQuotientMap_subgroup_mul _ (d s) j⟩
  change g⁻¹ * l.val * c = (d s).val.val * j.val
  rw [hd]
  change g⁻¹ * l.val * c = g⁻¹ * (l.val * (g * j.val * c⁻¹)⁻¹) * g * j.val
  group

end Langlands.QuotientIntegration
