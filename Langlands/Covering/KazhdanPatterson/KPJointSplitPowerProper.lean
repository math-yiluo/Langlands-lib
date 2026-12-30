import Langlands.Covering.KazhdanPatterson.KPJointSplitLiftAbel
import Langlands.Covering.KazhdanPatterson.KPJointSplitPeriod
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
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
private theorem integrable_weighted_slice (x : X) {w : Y × H → ℂ} (hw : Continuous w) :
    Integrable (fun p => w p * f x p) (μ.prod ν) := by
  have hu : Continuous (f x) := hf.comp (show Continuous (fun p : Y × H => (x,p)) from
    continuous_const.prodMk continuous_id)
  have hs : HasCompactSupport (f x) :=
    HasCompactSupport.of_support_subset_isCompact hT fun p hp => h x p hp
  exact (hw.mul hu).integrable_of_hasCompactSupport hs.mul_left

omit [T2Space Y] [T2Space H] in
private theorem continuous_weighted_integral [SecondCountableTopology X] [LocallyCompactSpace X]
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
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open scoped Pointwise Classical CompactlySupported
open Langlands.QuotientIntegration Langlands.Global.AdelicBlockDeterminantCharacter
open scoped NNReal _root_.Matrix
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ
local notation "π" => leftQuotientMap Λ
local notation "D" => rationalDiagonal F
local notation "R" => Fin 2 → Fˣ
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
private local instance : DiscreteTopology (Λ) := discreteTopology_subgroupOf Δ Z
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
private local instance : T1Space (Z) := T2Space.t1Space
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) F
local notation "d" => diagonalDegree F
local notation "l" => diagonalFlow F

theorem rationalDiagonal_pow (s : R) (n : ℕ) : D (s ^ n) = (D s) ^ n := by
  apply Subtype.ext
  change kpTraceNormOneEmbedding F 2 (δ (s ^ n)) = kpTraceNormOneEmbedding F 2 (δ s) ^ n
  rw [map_pow, map_pow]


variable (n : ℕ) [NeZero n]

private theorem finite_rational_fibre (a : Z) :
    {b : (↥Z) | b ∈ Λ ∧ b ^ n = a}.Finite := by
  by_cases h : ∃ s : R, (D s) ^ n = a
  · obtain ⟨s,rfl⟩ := h
    let f : (Fin 2 → rootsOfUnity n F) → (↥Z) := fun t => D (fun i => (t i).val * s i)
    refine (Set.finite_range f).subset ?_
    rintro b ⟨hb,he⟩
    obtain ⟨v,rfl⟩ := (mem_rationalDiagonal_iff F b).mp hb
    rw [← rationalDiagonal_pow, ← rationalDiagonal_pow] at he
    have hv := rationalDiagonal_injective F he
    let t : Fin 2 → rootsOfUnity n F := fun i => ⟨v i / s i, (mem_rootsOfUnity ..).mpr (by
      rw [div_pow, div_eq_one]
      exact congrFun hv i)⟩
    exact ⟨t,congrArg (D) (funext fun i => div_mul_cancel (v i) (s i))⟩
  · refine Set.finite_empty.subset ?_
    rintro b ⟨hb,he⟩
    obtain ⟨s,rfl⟩ := (mem_rationalDiagonal_iff F b).mp hb
    exact (h ⟨s,he⟩).elim

private theorem finite_rational_power {V : Set (↥Z)} (hV : IsCompact V) :
    {b : (↥Z) | b ∈ Λ ∧ b ^ n ∈ V}.Finite := by
  have hc : IsClosed (Λ : Set (↥Z)) := Subgroup.isClosed_of_discreteTopology
  have hk : IsCompact (Subtype.val ⁻¹' V : Set (↥Λ)) := hc.isClosedEmbedding_subtypeVal.isCompact_preimage hV
  have hf := hk.finite_of_discrete
  refine (hf.biUnion (fun a _ => finite_rational_fibre F n a.val)).subset ?_
  rintro b ⟨hb,he⟩
  exact Set.mem_biUnion (x := (⟨b ^ n,Subgroup.pow_mem _ hb n⟩ : ↥Λ)) he ⟨hb,rfl⟩

/-- Compact control of the diagonal power map follows from reduction and
finiteness of the rational fibres, even though there are infinitely many places. -/
theorem isCompact_preimage_diagonal_pow {V : Set (↥Z)} (hV : IsCompact V) :
    IsCompact ((fun z : Z => z ^ n) ⁻¹' V) := by
  obtain ⟨B,hB,_,hcov⟩ := exists_compact_diagonal_reduction F
  let A := ((fun z : Z => l (d z / n)) '' V) * B
  have hA : IsCompact A := (hV.image ((continuous_diagonalFlow F).comp
    ((continuous_diagonalDegree F).div_const _))).mul hB
  let T := {a : (↥Z) | a ∈ Λ ∧ a ^ n ∈ ((fun z : Z => z ^ n) '' A) * V⁻¹}
  have hT : T.Finite := finite_rational_power F n ((hA.image (continuous_pow n)).mul hV.inv)
  refine (hT.isCompact.inv.mul hA).of_isClosed_subset (hV.isClosed.preimage (continuous_pow n)) ?_
  intro z hz
  obtain ⟨a,ha,y,hy,he⟩ := hcov z
  have hAz : a * z ∈ A := by
    rw [he]
    refine ⟨_,⟨z ^ n,hz,?_⟩,y,hy,rfl⟩
    change l (d (z ^ n) / n) = l (d z)
    rw [diagonalDegree_pow,mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  have ht : a ∈ T := by
    refine ⟨ha,(a*z)^n,⟨_,hAz,rfl⟩,(z^n)⁻¹,?_,?_⟩
    · exact Set.inv_mem_inv.mpr hz
    · change (a*z)^n * (z^n)⁻¹ = a^n
      rw [(show Commute a z from ordinaryDiagonal_commute F a z).mul_pow,mul_inv_cancel_right]
  exact ⟨a⁻¹,Set.inv_mem_inv.mpr ht,a*z,hAz,inv_mul_cancel_left _ _⟩

open Langlands.Global.RestrictionSplitCentre KTheory
attribute [local instance] trivialCoefficientAction
variable {F n} {hζ : (primitiveRoots n F).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "M" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "A" => Adeles F
local notation "H" => jordanCompact F
local notation "P" => Adeles F × (↥H)
private local instance (i : KTheory.NumberFieldPlace F) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace F) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : CompactSpace (H) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)

theorem compact_splitCoverAbelKernel (u : C_c(M, ℂ)) :
    ∃ V : Set (↥Z), IsCompact V ∧ ∃ T : Set P, IsCompact T ∧
      ∀ z x, splitCoverAbelKernel C u z x ≠ 0 → z ∈ V ∧ x ∈ T := by
  obtain ⟨V,hV,T,hT,h⟩ := compact_splitCoverAbelKernel_pow C u
  exact ⟨_,isCompact_preimage_diagonal_pow F n hV,T,hT,h⟩

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (Adeles F)] [BorelSpace (Adeles F)]
  (μA : Measure (Adeles F)) [IsAddHaarMeasure μA]
  (μH : Measure (↥(jordanCompact F))) [IsHaarMeasure μH]
private local instance : SecondCountableTopology (H) := TopologicalSpace.Subtype.secondCountableTopology (H : Set N)
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus F).locallyCompactSpace
private local instance : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set N)
private local instance : R1Space (Z) := T2Space.r1Space
private local instance : T2Space (H) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ H)).t2Space

omit [LocallyCompactSpace (N)] in
theorem integrable_splitCoverAbelKernel (u : C_c(M, ℂ)) (z : Z) {w : P → ℂ} (hw : Continuous w) :
    Integrable (fun x => w x * splitCoverAbelKernel C u z x) (μA.prod μH) := by
  obtain ⟨_,_,T,hT,h⟩ := compact_splitCoverAbelKernel C u
  exact integrable_weighted_slice μA μH (continuous_splitCoverAbelKernel C u) hT
    (fun z x hx => (h z x hx).2) z hw

/-- The covering Abel transform on ordinary diagonal roots with a continuous weight. -/
def splitCoverAbelTest (u : C_c(M, ℂ)) (w : (↥Z) → P → ℂ) (hw : Continuous (Function.uncurry w)) :
    C_c(↥Z, ℂ) where
  toFun z := ∫ x, w z x * splitCoverAbelKernel C u z x ∂μA.prod μH
  continuous_toFun := by
    obtain ⟨_,_,T,hT,h⟩ := compact_splitCoverAbelKernel C u
    exact continuous_weighted_integral μA μH (continuous_splitCoverAbelKernel C u) hT
      (fun z x hx => (h z x hx).2) hw
  hasCompactSupport' := by
    obtain ⟨V,hV,_,_,h⟩ := compact_splitCoverAbelKernel C u
    refine HasCompactSupport.of_support_subset_isCompact hV fun z hz => ?_
    by_contra hn
    apply hz
    have he (x : P) : splitCoverAbelKernel C u z x = 0 := of_not_not fun hx => hn (h z x hx).1
    simp [he]

end Langlands.KazhdanPatterson.RankTwoMoments
