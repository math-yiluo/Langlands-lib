import Langlands.Global.SplitCoverLeftCosetProjection
import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch

/-! # Comparing two central integrals through a common image -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure _root_.Topology Filter
open scoped NNReal

variable {G H L : Type*} [Group G] [Group H] [Group L]

/-- Fibre product for comparing cover projection and a scalar power map. -/
def kpTraceFibreProduct (p : G →* L) (q : H →* L) : Subgroup (G × H) where
  carrier := {x | p x.1 = q x.2}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change p (x.1 * y.1) = q (x.2 * y.2)
    rw [map_mul,map_mul,show p x.1 = q x.2 from hx,show p y.1 = q y.2 from hy]
  inv_mem' := by
    intro x hx
    change p x.1⁻¹ = q x.2⁻¹
    rw [map_inv,map_inv,show p x.1 = q x.2 from hx]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [T2Space G] in
private theorem integral_scale_surjection (p : G →* H) (hc : Continuous p)
    (hs : Function.Surjective p) (hk : Set.Finite (p.ker : Set G))
    (μ : Measure G) [IsHaarMeasure μ] (ν : Measure H) [IsHaarMeasure ν] :
    ∃ a : ℝ, 0 < a ∧ ∀ f : H → ℂ, Continuous f →
      (∫ x, f (p x) ∂μ) = (a : ℂ) * ∫ y, f y ∂ν := by
  have ht := Global.isProperMap_groupHom_of_finiteKernel hc
    (p.isOpenMap_of_sigmaCompact hs hc) hs hk
  have := isHaarMeasure_map μ p hc hs (isProperMap_iff_tendsto_cocompact.mp ht).2
  refine ⟨haarScalarFactor (μ.map p) ν, haarScalarFactor_pos_of_isHaarMeasure _ _, fun f hf => ?_⟩
  rw [← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
  conv_lhs => rw [isMulLeftInvariant_eq_smul (μ.map p) ν]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

variable [TopologicalSpace L] [T2Space L]

/-- For two continuous homomorphisms with finite kernels, compare tests agreeing on the
fibre product. The preimage of the second range must be open, and the first test must
vanish off that preimage. The second test is automatically continuous. -/
theorem exists_kpTraceFibreScale (p : G →* L) (q : H →* L)
    (hp : Continuous p) (hq : Continuous q)
    (hpk : Set.Finite (p.ker : Set G)) (hqk : Set.Finite (q.ker : Set H))
    (hs : ∀ y, ∃ x, p x = q y) (ho : IsOpen (p ⁻¹' (q.range : Set L)))
    (μ : Measure G) [IsHaarMeasure μ] (ν : Measure H) [IsHaarMeasure ν] :
    ∃ a : ℝ, 0 < a ∧ ∀ (f : G → ℂ) (g : H → ℂ), Continuous f →
      (∀ x, p x ∉ q.range → f x = 0) → (∀ x y, p x = q y → f x = g y) →
      Continuous g ∧ (a : ℂ) * (∫ x, f x ∂μ) = ∫ y, g y ∂ν := by
  let S := q.range.comap p
  have hopen : IsOpen (S : Set G) := ho
  have : LocallyCompactSpace S := hopen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let m := μ.comap S.subtype
  have hm : m.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μ
    (f := S.subtype) hopen.isOpenEmbedding_subtypeVal
  let P := kpTraceFibreProduct p q
  have hc : IsClosed (P : Set (G × H)) := isClosed_eq (hp.comp continuous_fst) (hq.comp continuous_snd)
  have : LocallyCompactSpace P := hc.locallyCompactSpace
  let : MeasurableSpace P := borel _
  have : BorelSpace P := ⟨rfl⟩
  let l : P →* S := ((MonoidHom.fst G H).comp P.subtype).codRestrict S
    (fun x => ⟨x.val.2,(show p x.val.1 = q x.val.2 from x.property).symm⟩)
  let r : P →* H := (MonoidHom.snd G H).comp P.subtype
  have hl : Continuous l := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hr : Continuous r := continuous_snd.comp continuous_subtype_val
  have hls : Function.Surjective l := by
    rintro ⟨x,y,hy⟩
    exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
  have hrs : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨⟨(x,y),hx⟩,rfl⟩
  have hlk : Set.Finite (l.ker : Set P) := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine ((Set.finite_singleton (1 : G)).prod hqk).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x.val.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact ⟨hx',MonoidHom.mem_ker.mpr ((show p x.val.1 = q x.val.2 from x.property).symm.trans
      (by rw [hx',map_one]))⟩
  have hrk : Set.Finite (r.ker : Set P) := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine (hpk.prod (Set.finite_singleton (1 : H))).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x.val.2 = 1 := MonoidHom.mem_ker.mp hx
    exact ⟨MonoidHom.mem_ker.mpr ((show p x.val.1 = q x.val.2 from x.property).trans
      (by rw [hx',map_one])),hx'⟩
  have : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology S := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨a,ha,ea⟩ := integral_scale_surjection l hl hls hlk haar m
  obtain ⟨b,hb,eb⟩ := integral_scale_surjection r hr hrs hrk haar ν
  refine ⟨a / b, div_pos ha hb, fun f g hf hz he => ?_⟩
  have he' : (fun x : P => f (l x).val) = g ∘ r := funext fun x => he _ _ x.property
  have hg : Continuous g := by
    rw [((r.isOpenMap_of_sigmaCompact hrs hr).isQuotientMap hr hrs).continuous_iff,← he']
    exact hf.comp (continuous_subtype_val.comp hl)
  refine ⟨hg,?_⟩
  have hμ : (∫ x : S, f x.val ∂m) = ∫ x, f x ∂μ := by
    refine (integral_subtype_comap (μ := μ) hopen.measurableSet f).trans ?_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact hz
  have e := ea (fun x => f x.val) (hf.comp continuous_subtype_val)
  rw [he',hμ] at e
  rw [Complex.ofReal_div,div_mul_eq_mul_div,← e,div_eq_iff (Complex.ofReal_ne_zero.mpr hb.ne'),
    mul_comm]
  exact eb g hg

end Langlands.KazhdanPatterson
