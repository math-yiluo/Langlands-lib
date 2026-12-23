import Langlands.Covering.KazhdanPatterson.KPJointSplitMeasure
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularSplitKernel

/-! # Compactly supported Abel transforms on the norm-one diagonal group -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open scoped Pointwise Classical CompactlySupported
variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "A" => Adeles F
local notation "Z" => ordinaryDiagonal F
local notation "K" => jordanCompact F
local notation "B" => jordanBorel F
local notation "P" => Adeles F × (↥K)
local notation "U" => fun x : A => normOneShear F (Multiplicative.ofAdd x)
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : CompactSpace (K) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)

theorem isClosed_splitTorus : IsClosed (Z : Set N) :=
  isClosed_ordinaryDiagonal_of_regular F ![1,-1] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [Units.ext_iff] at hij))

/-- An ordinary test in upper triangular coordinates averaged later over the standard compact. -/
def splitAbelKernel (u : C_c(↥N, ℂ)) (z : Z) (p : P) : ℂ :=
  u (p.2.val⁻¹ * (z.val * (U) p.1) * p.2.val)

theorem continuous_splitAbelKernel (u : C_c(↥N, ℂ)) :
    Continuous (Function.uncurry (splitAbelKernel F u)) := by
  have hk : Continuous (fun p : (↥Z) × P => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact u.continuous.comp ((hk.inv.mul ((continuous_subtype_val.comp continuous_fst).mul
    ((continuous_normOneShear F).comp (continuous_fst.comp continuous_snd)))).mul hk)

/-- Both the diagonal and shear variables range over fixed compact sets
whenever the kernel is nonzero. This also holds on the scalar diagonal. -/
theorem compact_splitAbelKernel (u : C_c(↥N, ℂ)) :
    ∃ D : Set (↥Z), IsCompact D ∧ ∃ T : Set P, IsCompact T ∧
      ∀ z p, splitAbelKernel F u z p ≠ 0 → z ∈ D ∧ p ∈ T := by
  let C := ((K) : Set N) * tsupport u * ((K) : Set N)⁻¹
  have hC : IsCompact C := ((isCompact_jordanCompact F).mul u.hasCompactSupport.isCompact).mul
    (isCompact_jordanCompact F).inv
  let S := (splitBorelChart F) ⁻¹' (Subtype.val ⁻¹' C)
  have hS : IsCompact S := (splitBorelChart F).isCompact_preimage.mpr
    ((isClosed_jordanBorel F).isClosedEmbedding_subtypeVal.isCompact_preimage hC)
  refine ⟨Prod.fst '' S,hS.image continuous_fst,(Prod.snd '' S) ×ˢ Set.univ,
    (hS.image continuous_snd).prod isCompact_univ,fun z p hp => ?_⟩
  have hs : (z,p.1) ∈ S := by
    change z.val * (U) p.1 ∈ C
    let y := p.2.val⁻¹ * (z.val * (U) p.1) * p.2.val
    have hy : y ∈ tsupport u := subset_tsupport u hp
    refine ⟨p.2.val * y,⟨_,p.2.property,_,hy,rfl⟩,p.2.val⁻¹,?_,?_⟩
    · simp
    · simp [y, mul_assoc]
  exact ⟨⟨_,hs,rfl⟩,⟨_,hs,rfl⟩,Set.mem_univ _⟩

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (Adeles F)] [BorelSpace (Adeles F)]
  (μA : Measure (Adeles F)) [IsAddHaarMeasure μA]
  (μK : Measure (↥(jordanCompact F))) [IsHaarMeasure μK]

private local instance : SecondCountableTopology (K) := TopologicalSpace.Subtype.secondCountableTopology (K : Set N)
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus F).locallyCompactSpace
private local instance : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set N)
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
private local instance : R1Space (Z) := T2Space.r1Space
private local instance : T2Space (K) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ K)).t2Space

section Average
variable {X Y H : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [T2Space Y] [T2Space H] [LocallyCompactSpace Y] [CompactSpace H]
  [SecondCountableTopology H]
  [MeasurableSpace Y] [MeasurableSpace H] [BorelSpace Y] [BorelSpace H]
  (μ : Measure Y) (ν : Measure H) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  {f : X → Y × H → ℂ} (hf : Continuous (Function.uncurry f)) {T : Set (Y × H)}
  (hT : IsCompact T) (h : ∀ x p, f x p ≠ 0 → p ∈ T)
include hf hT h

omit [LocallyCompactSpace Y] [CompactSpace H] in
private theorem integrable_slice (x : X) {w : Y × H → ℂ} (hw : Continuous w) :
    Integrable (fun p => w p * f x p) (μ.prod ν) := by
  have hu : Continuous (f x) := hf.comp (show Continuous (fun p : Y × H => (x,p)) from
    continuous_const.prodMk continuous_id)
  have hs : HasCompactSupport (f x) :=
    HasCompactSupport.of_support_subset_isCompact hT fun p hp => h x p hp
  exact (hw.mul hu).integrable_of_hasCompactSupport hs.mul_left

omit [T2Space Y] [T2Space H] in
private theorem continuous_average [SecondCountableTopology X] [LocallyCompactSpace X]
    {w : X → Y × H → ℂ} (hw : Continuous (Function.uncurry w)) :
    Continuous (fun x => ∫ p, w x p * f x p ∂μ.prod ν) := by
  let g := fun x p => w x p * f x p
  have hg : Continuous (Function.uncurry g) := hw.mul hf
  refine (continuous_parametric_integral_of_continuous (μ := μ.prod ν) hg hT).congr fun x => ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have he : f x p = 0 := of_not_not fun hn => hp (h x p hn)
  exact mul_eq_zero_of_right _ he

end Average

/-- Integrate a weighted triangular kernel in the unipotent and compact variables. -/
def splitAbelTransform (u : C_c(↥N, ℂ)) (w : (↥Z) → P → ℂ) (z : Z) : ℂ :=
  ∫ p, w z p * splitAbelKernel F u z p ∂μA.prod μK

omit [LocallyCompactSpace (N)] in
theorem integrable_splitAbelKernel (u : C_c(↥N, ℂ)) (z : Z) {w : P → ℂ} (hw : Continuous w) :
    Integrable (fun p => w p * splitAbelKernel F u z p) (μA.prod μK) := by
  obtain ⟨_,_,T,hT,h⟩ := compact_splitAbelKernel F u
  exact integrable_slice μA μK (continuous_splitAbelKernel F u) hT (fun x p hp => (h x p hp).2) z hw

theorem continuous_splitAbelTransform (u : C_c(↥N, ℂ)) {w : (↥Z) → P → ℂ}
    (hw : Continuous (Function.uncurry w)) : Continuous (splitAbelTransform F μA μK u w) := by
  obtain ⟨_,_,T,hT,h⟩ := compact_splitAbelKernel F u
  exact continuous_average μA μK (continuous_splitAbelKernel F u) hT (fun x p hp => (h x p hp).2) hw

omit [LocallyCompactSpace (N)] [SecondCountableTopology (N)] [BorelSpace (N)] [BorelSpace A]
  [IsAddHaarMeasure μA] [IsHaarMeasure μK] in
theorem hasCompactSupport_splitAbelTransform (u : C_c(↥N, ℂ)) (w : (↥Z) → P → ℂ) :
    HasCompactSupport (splitAbelTransform F μA μK u w) := by
  obtain ⟨D,hD,_,_,h⟩ := compact_splitAbelKernel F u
  refine HasCompactSupport.of_support_subset_isCompact hD fun z hz => ?_
  by_contra hn
  apply hz
  have he (p : P) : splitAbelKernel F u z p = 0 := of_not_not fun hp => hn (h z p hp).1
  simp [splitAbelTransform, he]

end Langlands.KazhdanPatterson.RankTwoMoments
