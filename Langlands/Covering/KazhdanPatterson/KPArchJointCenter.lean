import Langlands.Covering.KazhdanPatterson.KPArchSignedTransfer

/-! # Scalar values of the joint transfer -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
open scoped Classical
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange KTheory NumberField Global GeneralLinear Function _root_.MeasureTheory
attribute [local instance] trivialCoefficientAction

private theorem prod_slice {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    (f : (∀ i, X i) → ℂ) (x y : ∀ i, X i) (u w : ι → ℂ)
    (h : ∀ i t, u i * f (update t i (x i)) = w i * f (update t i (y i))) :
    (∏ i, u i) * f x = (∏ i, w i) * f y := by
  let t := fun (s : Finset ι) i => if i ∈ s then x i else y i
  have H (s : Finset ι) : (∏ i ∈ s, u i) * f (t s) = (∏ i ∈ s, w i) * f y := by
    induction s using Finset.induction_on with
    | empty => simp [t]
    | @insert i s hi ih =>
      have hx : t (insert i s) = update (t s) i (x i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [t]
        · simp [t, hj]
      have hy : update (t s) i (y i) = t s := by
        rw [show y i = t s i from by simp [t,hi], update_eq_self]
      rw [Finset.prod_insert hi, Finset.prod_insert hi, hx, mul_comm (u i), mul_assoc,
        h i (t s), hy, mul_left_comm, ih, ← mul_assoc]
  simpa [t] using H Finset.univ

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  {P : ArchimedeanPlaceModel K 𝕜} {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => kpPureArchimedeanSubgroup C.datum

variable (C he) in
/-- The assembled signed star coordinates of a rational scalar at infinity. -/
def jointStarScalar (a : Kˣ) : G :=
  kpArchAssembly C.datum fun v => kpTraceStarCoordinate C (scalar a) (.inr v)
    (kpRankTwoTraceSigns he (scalar a) (scalar_trace_ne a) (.inr v))

theorem jointTransfer_scalar (T : ∀ v : I, MatchingOperator v C he)
    (hc : ∀ v, MatchesCenter (T v)) {f : (∀ v : I, (L) v) → ℂ}
    (hf : IsJointSphericalTest f) (a : Kˣ) :
    jointTransfer T f (jointStarScalar C he a) = ((n : ℂ) ^ Module.finrank ℚ K)⁻¹ *
      f (fun v => baseChange K (placeCompletion K (.inr v)) 2 (scalar a)) := by
  let z := fun v : I => kpTraceStarCoordinate C (scalar a) (.inr v)
    (kpRankTwoTraceSigns he (scalar a) (scalar_trace_ne a) (.inr v))
  rw [jointStarScalar, jointTransfer_assembly]
  refine (prod_slice f (fun v => (T v).point (z v).right)
    (fun v => baseChange K (placeCompletion K (.inr v)) 2 (scalar a))
    (fun v => (T v).weight (z v)) (fun v => ((n : ℂ) ^ v.mult)⁻¹)
    (fun v t => hc v a _ (hf.2.2 v t))).trans ?_
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

variable (P C he) in
theorem exists_signedTransferData_center :
    ∃ d : SignedTransferData P C he, ∀ v, MatchesCenter (d.T v) := by
  have ht (v : I) : ∃ T : MatchingOperator v C he, MatchesCenter T := by
    rcases v.isReal_or_isComplex with hv | hv
    · obtain ⟨⟨D,hD⟩⟩ := nonempty_triangleMatchingWithCenter (.ofIsReal hv) C he
      exact ⟨D.op, hD⟩
    · obtain ⟨⟨D,hD⟩⟩ := nonempty_triangleMatchingWithCenter (.ofIsComplex hv) C he
      exact ⟨D.op, hD⟩
  choose T hT using ht
  obtain ⟨⟨D,hD⟩⟩ := nonempty_triangleMatchingWithCenter P C he
  refine ⟨⟨D, update T P.place D.op, update_self ..⟩, ?_⟩
  intro v
  by_cases hv : v = P.place
  · subst v; simpa only [update_self] using hD
  · simpa only [update_of_ne hv] using hT v

theorem SignedTransferData.scalar_value (d : SignedTransferData P C he)
    (hc : ∀ v, MatchesCenter (d.T v))
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K) (a : Kˣ) :
    d.kernel μ s (jointStarScalar C he a) = ((n : ℂ) ^ Module.finrank ℚ K)⁻¹ *
      signedJointSource P μ s (fun v => baseChange K (placeCompletion K (.inr v)) 2 (scalar a)) :=
  jointTransfer_scalar d.T hc (signedJointSource_spherical P μ s) a

end Langlands.KazhdanPatterson.KPArchRadial
