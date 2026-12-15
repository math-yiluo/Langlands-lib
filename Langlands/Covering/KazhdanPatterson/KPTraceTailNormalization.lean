import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Covering.KazhdanPatterson.KPTraceUnitScale
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor

/-! # Normalization of the unscaled unit factors almost everywhere -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction

/-- A normalized central average taking the value one on a subgroup forces the
character to be trivial on its intersection with the centre. -/
theorem kpTraceCentralLevelUnit.trivial {Y : Type} [Group Y] [MeasurableSpace (Subgroup.center Y)]
    [MeasurableMul (Subgroup.center Y)] {U : Subgroup Y} {f : Y → ℂ}
    {μ : Measure (Subgroup.center Y)} [μ.IsMulRightInvariant] {ξ : Subgroup.center Y →* ℂˣ}
    (h : kpTraceCentralLevelUnit U (centerAverage μ ξ f)) (z : Subgroup.center Y) (hz : z.val ∈ U) :
    ξ z = 1 := by
  have he := centerAverage_mul μ ξ f z 1
  rw [mul_one,h.1 _ hz,h.1 _ U.one_mem,mul_one,eq_comm,inv_eq_one] at he
  exact Units.ext he

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "P" => fun w => projection ((D).localCocycle w)

/-- The factorization property of the local measures and characters, for all
test families, retaining just the paired central averages. -/
def TensorAverages [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ) : Prop :=
  letI := C.topology
  ∀ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ), kpTraceTensorFactors D C.ε.val f u →
    ∃ F U, kpTraceFactoredPair D (Nat.succ_ne_zero r) C.ε.val
      (fun w => centerAverage (m w) (ξ w) (f w)) (fun w => centerAverage (p w) (η w) (u w)) F U

theorem TensorAverages.normalized [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.TensorAverages m p ξ η) :
    ∀ᶠ w : V in cofinite, centerAverage (m w) (ξ w) (kpTraceLinearTailUnit w) 1 = 1 ∧
      centerAverage (p w) (η w) (kpTraceTailUnit D C.ε.val w) 1 = 1 := by
  let := C.topology
  obtain ⟨f,u,ht,he⟩ := C.exists_tame_tensor
  obtain ⟨F,U,hpair⟩ := h f u ht
  filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n,hpair.2.2] with w hw hp
  rw [← (he w hw).1,← (he w hw).2]
  have h1 : kpTraceUnitDetAt (r := r+1) w 1 := determinant_mem_unitSubgroup (O w) ((I) w).one_mem
  exact ⟨(hp.1 1 h1).trans (ite_eq_left ((I) w).one_mem),
    (hp.2 1 h1).trans (kpTraceTailUnit_on_level D C.ε.val w hw _ ((D).liftedLevel w).one_mem)⟩

private theorem central_right {X : Type} [Group X] [MeasurableSpace (Subgroup.center X)]
    (ν : Measure (Subgroup.center X)) [ν.IsMulLeftInvariant] : ν.IsMulRightInvariant := by
  constructor
  intro x
  have he : (fun y : Subgroup.center X => y * x) = fun y => x * y :=
    funext fun y => Subtype.ext (Subgroup.mem_center_iff.mp x.property y.val)
  rw [he, map_mul_left_eq_self]

theorem TensorAverages.unramified [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.TensorAverages m p ξ η) [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    [∀ w, (m w).IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    ∀ᶠ w : V in cofinite, (∀ z : Subgroup.center ((L) w), z.val ∈ (I) w → ξ w z = 1) ∧
      (∀ z : Subgroup.center (B w), z.val ∈ (D).liftedLevel w → η w z = 1) ∧
      kpTraceUnitScale (m w) ((I) w) = 1 ∧ kpTraceUnitScale (p w) (((I) w).comap (P w)) = 1 := by
  let := C.topology
  let := C.group
  intro _ _
  filter_upwards [h.normalized C, eventually_kpNumberFieldTamePlaces (K := K) n,
    kpTrace_compact_open_levels (K := K) n (r+1)] with w hn hw hk
  have he : J w = (I) w := ite_eq_left hw
  rw [he] at hk
  obtain ⟨ht,hl,hs⟩ := kpTrace_place_topology K (r+1) w
  obtain ⟨ht',hl',hs'⟩ := kpTrace_local_cover_topology ((D).localCocycle w) (C.proj w)
  have := central_right (m w)
  have := central_right (p w)
  have hξ := (kpTraceLinearTailUnit_level (Nat.succ_ne_zero r) w (m w) (ξ w) hn.1).trivial
  have hη := (kpTraceTailUnit_level D (Nat.succ_ne_zero r) C.ε.val w hw (p w) (η w) hn.2).trivial
  have hε (a : rootsOfUnity n K) : η w ⟨inl ((D).localCocycle w) a,
      ((D).localCocycle w).inl_mem_center a⟩ = C.ε.val a := by
    let z : Subgroup.center (B w) := ⟨inl ((D).localCocycle w) a, ((D).localCocycle w).inl_mem_center a⟩
    have hz := centerAverage_mul (p w) (η w) (kpTraceTailUnit D C.ε.val w) z 1
    have hi : kpTraceUnitDetAt w z.val.right := determinant_mem_unitSubgroup (O w) ((I) w).one_mem
    rw [mul_one, kpTraceTailUnit_average D (Nat.succ_ne_zero r) C.ε.val w he _ _ hn.2 _ hi,
      hn.2,mul_one,kpTraceTailUnit,ite_eq_left (show z.val.right ∈ (I) w from ((I) w).one_mem),
      Units.val_inv_eq_inv_val, inv_inj] at hz
    exact Units.ext hz.symm
  exact ⟨hξ,hη,(kpTraceLinearTailUnit_scale w (m w) (ξ w) hk.2 hk.1 hξ).2.2 hn.1,
    (kpTraceTailUnit_scale D C.ε.val w hw (p w) (η w) (C.proj w) hk.2 hk.1 hε hη).2.2 hn.2⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
