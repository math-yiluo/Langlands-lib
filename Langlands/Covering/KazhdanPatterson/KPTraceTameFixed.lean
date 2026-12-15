import Langlands.Covering.KazhdanPatterson.KPTraceRealizedOperator
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine

/-! # Level invariance of the covering tensor operator -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

/-- Translation of a test before split integration translates the resulting
function by the second component. The first component disappears by Haar invariance. -/
theorem kpTraceNormalizedSplit_translate {Y P M : Type*} [Group Y] [TopologicalSpace Y]
    [Group P] [TopologicalSpace P] [MeasurableSpace P] [MeasurableMul P]
    [Group M] [TopologicalSpace M] (e : Y ≃ₜ* P × M) (α : Measure P) [α.IsMulLeftInvariant]
    (c : ℂ) (k : Y → ℂ) (a : Y) (g : M) :
    kpTraceNormalizedSplit e α c k ((e a).2 * g) =
      kpTraceNormalizedSplit e α c (fun y => k (a*y)) g := by
  unfold kpTraceNormalizedSplit kpTraceSplitAverage
  rw [← integral_mul_left_eq_self (fun p => c⁻¹ * k (e.symm (p, (e a).2 * g))) (e a).1]
  apply integral_congr_ae (Eventually.of_forall fun p => ?_)
  change c⁻¹ * k (e.symm (e a * (p,g))) = _
  rw [map_mul,e.symm_apply_apply]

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
local notation "P" => fun w => projection ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 3500
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance splitBorel : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- At every tame finite place outside `S` the image is fixed by the
lifted maximal compact subgroup in twisted local coordinates. -/
def TameFixed (S : Finset V) :
    letI := C.topology
    letI := (D).adelicTopology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)},
      IsKPQuotientRightInvariant D C.rationalLift δ → (Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ) → Prop := by
  let := C.topology
  let := (D).adelicTopology
  intro δ hδ T
  exact ∀ (v : Global.FinitePlace K), Sum.inl v ∉ S →
    ∀ (hv : (Sum.inl v : V) ∈ kpNumberFieldTamePlaces (K := K) n) g,
    g ∈ (C.tameSplit v hv).lift.range → ∀ x, kpL2RightAction δ hδ
      (kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs g) (T x) = T x

theorem tail_level (w : V) (hw : w ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpTraceLevelUnit ((D).liftedLevel w) (inl ((D).localCocycle w)) C.ε.val⁻¹
      (kpTraceTailUnit D C.ε.val w) := by
  refine ⟨kpTraceTailUnit_genuine D C.ε.val w,kpTraceTailUnit_on_level D C.ε.val w hw,?_⟩
  intro y hy
  have he : J w = (I) w := ite_eq_left hw
  have hi : y.right ∈ (I) w := by_contra fun hn => hy (ite_eq_right hn)
  refine ⟨y.left,sectionMap ((D).localCocycle w) y.right,?_,(inl_mul_sectionMap _ y).symm⟩
  rw [(D).mem_liftedLevel_iff,he]
  exact ⟨rfl,hi⟩

theorem TameOutside.left [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u) (hfac : letI := C.topology; kpTraceTensorFactors D C.ε.val f u)
    (w : V) (hw : w ∉ S) (k : B w) (hk : k ∈ (D).liftedLevel w) (y : (D).cocycle.Extension) :
    (D).restrictedTensor u ((D).localEmbedding w k * y) = (D).restrictedTensor u y := by
  let := C.topology
  have hu := hfac.2.2.2.1
  obtain ⟨x,rfl⟩ := (D).coverMap_surjective y
  change (D).restrictedTensor u ((D).coverMap (RestrictedProduct.mulSingle (D).liftedLevel w k) * _) = _
  rw [← map_mul,hu.restrictedTensor_coverMap,hu.restrictedTensor_coverMap]
  apply finprod_congr
  intro i
  rw [RestrictedProduct.mul_apply]
  by_cases hi : i = w
  · subst i
    rw [RestrictedProduct.mulSingle_eq_same,(ht w hw).2.2.2.2,Pi.smul_apply,Pi.smul_apply,
      (C.tail_level w (ht w hw).1).left ((D).localCocycle w).inl_mem_center k hk]
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hi,one_mul]

theorem TameOutside.fixed [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u) (hfac : letI := C.topology; kpTraceTensorFactors D C.ε.val f u)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (t : ℂ) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)}
      (hδ : IsKPQuotientRightInvariant D C.rationalLift δ) [MeasurableSpace M]
      {μ : Measure M} {F : M → ℂ} {Ω : Subgroup.center (D).cocycle.Extension →* ℂˣ}
      {T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ},
    kpTraceTensorOperator D C.rationalLift hδ Ω C.ε.val μ
      (kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
        (fun a => Subtype.ext a.property) α t u) F T → C.TameFixed S hδ T := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro δ hδ _ μ F Ω T hT v hv h g hg x
  rw [C.traceLocalEquiv_embedding v g]
  refine hT.2.2.2.2.2 _ ?_ x
  intro y
  let k := C.traceLocalEquiv v g
  let a := (D).localEmbedding (.inl v) k
  have he : (d a).2 = q a := by rw [kpTraceCoverSplit_apply]
  change kpTraceNormalizedSplit d α t ((D).restrictedTensor u) (q a * y) = _
  rw [← he,kpTraceNormalizedSplit_translate]
  have he' : (fun z => (D).restrictedTensor u (a*z)) = (D).restrictedTensor u :=
    funext (ht.left C hfac (.inl v) hv k ((C.traceLocalEquiv_level v h g).mpr hg))
  rw [he']
  rfl

end KPTraceCoverData
end Langlands.KazhdanPatterson
