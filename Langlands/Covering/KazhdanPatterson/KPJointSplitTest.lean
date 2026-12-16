import Langlands.Covering.KazhdanPatterson.KPJointAdelicTest
import Langlands.Covering.KazhdanPatterson.KPArchJointSplit
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicSplit
import Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit

/-! # Positive central coordinates of the two joint adelic tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands TraceFormula Global Filter KTheory KPArchRadial AdelicBlockDeterminantCharacter
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (by decide : (2 : ℕ) ≠ 0)
  (fun b => Subtype.ext b.property)

variable (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
  (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
  (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
  (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
open private scalarSection positiveUnitRoot determinantNorm_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private eval_scalarSection from Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit
local notation "G" => kpPureArchimedeanSubgroup C.datum
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)

/-- Ordinary adelic test before restriction to determinant norm one. -/
def kpJointFullLinearTest (g : AdelicGL K 2) : ℂ :=
  a (fun v => kpAdelicGLEval 2 (.inr v) g) * ∏ᶠ v, f v (kpAdelicGLEval 2 (.inl v) g)

theorem kpJointFullLinearTest_split (t : ℝ≥0ˣ) (g : H) :
    kpJointFullLinearTest a f (kpTraceNormSplit hr (t,g)) = kpJointLinearTest (splitTranslate a t) f g := by
  have hsplit : kpTraceNormSplit hr (t,g) = scalarSection t * g.val := rfl
  rw [hsplit]
  simp only [kpJointFullLinearTest, kpJointLinearTest, splitTranslate, splitScalar,
    map_mul, eval_scalarSection, one_mul]

variable {f u}

theorem kpJointFiniteData.fullCoverTest_mul_infinite (h : kpJointFiniteData C f u) (x : G)
    (g : (D).RestrictedLocalCovers) :
    kpJointFullCoverTest T a u (x.val * (D).coverMap g) =
      jointTransfer T a (x * kpArchAssembly D (fun v => g (.inr v))) * ∏ᶠ v, u v (g (.inl v)) := by
  obtain ⟨y,rfl⟩ := kpArchAssembly_surjective D x
  change kpJointFullCoverTest T a u ((D).coverMap (kpArchFamily D y) * (D).coverMap g) = _
  rw [← map_mul, h.fullCoverTest T a, ← map_mul]
  refine congrArg₂ (· * ·) rfl (finprod_congr fun v => ?_)
  change u v (1 * g (.inl v)) = _
  rw [one_mul]

open NumberField IsDedekindDomain in
private theorem finite_section (t : ℝ≥0ˣ) :
    AdelicGL.finite K 2 (scalarSection t) = 1 := by
  let b := PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * 2) t)
  let e := RingHom.snd (NumberField.InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  change Matrix.GeneralLinearGroup.map e (Matrix.GeneralLinearGroup.scalar (Fin 2) b) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar]
  have hb : Units.map e.toMonoidHom b = 1 := by apply Units.ext; rfl
  exact (congrArg (Matrix.GeneralLinearGroup.scalar (Fin 2)) hb).trans (map_one _)

variable (C) in
theorem exists_kpJointSplitLift :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∃ z : ℝ≥0ˣ →* G, Continuous z ∧
      (∀ t v, (z t).val.right (.inr v) = splitScalar v t) ∧ ∀ t, d (z t).val = (t,1) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨s,hs,hp,hZ⟩ := exists_kpSplitCentreLift_eq_range D C.levels C.proj hr
    (fun b => Subtype.ext b.property)
  have hmem (t) : s t ∈ G := by
    change AdelicGL.finite K 2 (p (s t)) = 1
    rw [hp, finite_section]
  refine ⟨s.codRestrict _ hmem, hs.subtype_mk hmem, ?_, ?_⟩
  · intro t v
    change (s t).right (.inr v) = kpAdelicGLEval 2 (.inr v) (scalarSection t)
    rw [← hp, kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  · intro t
    change d (s t) = (t,1)
    have hq : q (s t) = 1 := (QuotientGroup.eq_one_iff _).mpr (by rw [hZ]; exact ⟨t,rfl⟩)
    rw [kpTraceCoverSplit_apply, hp, determinantNorm_scalarSection hr, hq]

variable {T} in
theorem kpJointFiniteData.fullCoverTest_split (h : kpJointFiniteData C f u)
    (hT : ∀ v, MatchesSplitScalar (T v)) (t : ℝ≥0ˣ) (g : M) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    kpJointFullCoverTest T a u ((d).symm (t ^ n,g)) = kpJointCoverTest T (splitTranslate a t) u g := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨z,hc,hz,hd⟩ := exists_kpJointSplitLift C
  have hmul : (d).symm (t ^ n,g) = (z (t ^ n)).val * (d).symm (1,g) := by
    apply (d).injective
    rw [(d).apply_symm_apply, map_mul, hd, (d).apply_symm_apply, Prod.mk_mul_mk, mul_one, one_mul]
  rw [hmul, kpJointCoverTest]
  obtain ⟨x,hx⟩ := (D).coverMap_surjective ((d).symm (1,g))
  rw [← hx, h.fullCoverTest_mul_infinite T a, h.fullCoverTest T, jointTransfer_splitTranslate hT z hz hc]

end Langlands.KazhdanPatterson
