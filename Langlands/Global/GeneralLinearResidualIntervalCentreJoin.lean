import Langlands.Global.GeneralLinearResidualSingletonCrossingMeasure
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The centre space after joining two intervals

On the imaginary crossing plane the centres of the two joined intervals
coincide. Repeating the merged centre on both original intervals preserves
the rank-weighted centre equation and the Euclidean metric on block parameters.
-/

noncomputable section

open MeasureTheory Metric Set Submodule

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ}

/-- Delete interval `t` and add its length at position `h` in the remaining list. -/
def intervalJoinLengths (m : Fin (k + 1) → ℕ) (t : Fin (k + 1)) (h : Fin k) (i : Fin k) : ℕ :=
  (if i = h then m t else 0) + m (t.succAbove i)

theorem intervalJoinLengths_pos {m : Fin (k + 1) → ℕ} (hm : ∀ i, 0 < m i)
    (t : Fin (k + 1)) (h : Fin k) (i : Fin k) : 0 < intervalJoinLengths m t h i := by
  unfold intervalJoinLengths
  exact Nat.add_pos_right _ (hm (t.succAbove i))

private theorem sum_intervalJoinLengths_mul (m : Fin (k + 1) → ℕ)
    (t : Fin (k + 1)) (h : Fin k) (f : Fin k → ℝ) :
    ∑ i, (intervalJoinLengths m t h i : ℝ) * f i =
      (m t : ℝ) * f h + ∑ i, (m (t.succAbove i) : ℝ) * f i := by
  simp [intervalJoinLengths, Nat.cast_add, ite_mul, add_mul, Finset.sum_add_distrib, apply_ite]

private def duplicateCentre (t : Fin (k + 1)) (h : Fin k) (z : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  t.insertNth (z h) z

private theorem intervalCentreForm_join (m d : Fin (k + 1) → ℕ)
    (t : Fin (k + 1)) (h : Fin k) (hrank : d t = d (t.succAbove h)) (z : Fin k → ℝ) :
    intervalCentreForm m d (duplicateCentre t h z) =
      intervalCentreForm (intervalJoinLengths m t h) (d ∘ t.succAbove) z := by
  rw [intervalCentreForm_apply, intervalCentreForm_apply, Fin.sum_univ_succAbove _ t]
  simp only [duplicateCentre, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Nat.cast_mul,
    mul_assoc, Function.comp_apply, sum_intervalJoinLengths_mul, hrank]

/-- Lift the joined centres to the old list by copying the centre at `h` into
slot `t`. Equal block ranks ensure that the rank-weighted sum stays zero. -/
def intervalCentreJoinLift (m d : Fin (k + 1) → ℕ) (t : Fin (k + 1)) (h : Fin k)
    (hrank : d t = d (t.succAbove h)) :
    IntervalCentreSpace (intervalJoinLengths m t h) (d ∘ t.succAbove) →ₗ[ℝ]
      IntervalCentreSpace m d where
  toFun z := ⟨duplicateCentre t h z.val, by
    rw [LinearMap.mem_ker, intervalCentreForm_join m d t h hrank]
    exact LinearMap.mem_ker.mp z.property⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    change duplicateCentre t h (x + y).val i =
      duplicateCentre t h x.val i + duplicateCentre t h y.val i
    refine t.succAboveCases ?_ (fun j => ?_) i <;> simp [duplicateCentre]
  map_smul' c z := by
    apply Subtype.ext
    funext i
    change duplicateCentre t h (c • z).val i = c * duplicateCentre t h z.val i
    refine t.succAboveCases ?_ (fun j => ?_) i <;> simp [duplicateCentre]

@[simp]
theorem intervalCentreJoinLift_apply_self (m d : Fin (k + 1) → ℕ)
    (t : Fin (k + 1)) (h : Fin k) (hrank : d t = d (t.succAbove h))
    (z : IntervalCentreSpace (intervalJoinLengths m t h) (d ∘ t.succAbove)) :
    (intervalCentreJoinLift m d t h hrank z).val t = z.val h := by
  change duplicateCentre t h z.val t = z.val h
  simp [duplicateCentre]

@[simp]
theorem intervalCentreJoinLift_apply_succAbove (m d : Fin (k + 1) → ℕ)
    (t : Fin (k + 1)) (h : Fin k) (hrank : d t = d (t.succAbove h))
    (z : IntervalCentreSpace (intervalJoinLengths m t h) (d ∘ t.succAbove)) (i : Fin k) :
    (intervalCentreJoinLift m d t h hrank z).val (t.succAbove i) = z.val i := by
  change duplicateCentre t h z.val (t.succAbove i) = z.val i
  simp [duplicateCentre]

private theorem mem_intervalCentreJoinPlane_iff {m d : Fin (k + 1) → ℕ}
    (hm : ∀ i, 0 < m i) (t : Fin (k + 1)) (h : Fin k) (hrank : d t = d (t.succAbove h))
    (y : IntervalCentreEuclideanSpace m d) :
    y ∈ (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ ↔
      ((intervalCentreEuclideanEquiv m d hm).symm y).val t =
        ((intervalCentreEuclideanEquiv m d hm).symm y).val (t.succAbove h) := by
  have ht : 0 < (m t : ℝ) := by exact_mod_cast hm t
  have hh : 0 < (m (t.succAbove h) : ℝ) := by exact_mod_cast hm (t.succAbove h)
  have hdensity : √((m t : ℝ) * (m (t.succAbove h) : ℝ) /
      ((m t : ℝ) + (m (t.succAbove h) : ℝ))) ≠ 0 := by positivity
  rw [mem_orthogonal_singleton_iff_inner_right, inner_intervalCentreDifferenceUnitNormal,
    inv_norm_intervalCentreDifferenceNormal hm (t.ne_succAbove h) hrank, mul_eq_zero,
    or_iff_right hdensity, intervalCentreDifference_apply, sub_eq_zero]

/-- Duplicating the joined centre on the two original intervals identifies the
joined Euclidean space isometrically with the imaginary crossing plane. -/
def intervalCentreJoinIsometry {m d : Fin (k + 1) → ℕ} (hm : ∀ i, 0 < m i)
    (t : Fin (k + 1)) (h : Fin k) (hrank : d t = d (t.succAbove h)) :
    IntervalCentreEuclideanSpace (intervalJoinLengths m t h) (d ∘ t.succAbove) ≃ₗᵢ[ℝ]
      (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ := by
  let e := intervalCentreEuclideanEquiv m d hm
  let e' := intervalCentreEuclideanEquiv (intervalJoinLengths m t h) (d ∘ t.succAbove)
    (intervalJoinLengths_pos hm t h)
  let lift := intervalCentreJoinLift m d t h hrank
  let A := e.toLinearMap.comp (lift.comp e'.symm.toLinearMap)
  have hA (y) : A y ∈ (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ := by
    apply (mem_intervalCentreJoinPlane_iff hm t h hrank _).2
    change (e.symm (e (lift (e'.symm y)))).val t =
      (e.symm (e (lift (e'.symm y)))).val (t.succAbove h)
    rw [LinearEquiv.symm_apply_apply]
    simp [lift]
  refine LinearIsometryEquiv.ofSurjective
    { toLinearMap := A.codRestrict _ hA
      norm_map' := ?_ } ?_
  · intro y
    obtain ⟨z, rfl⟩ := e'.surjective y
    change ‖e (lift (e'.symm (e' z)))‖ = ‖e' z‖
    rw [LinearEquiv.symm_apply_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [e, e', norm_sq_intervalCentreEuclideanEquiv]
    rw [Fin.sum_univ_succAbove _ t]
    simp only [lift, intervalCentreJoinLift_apply_self, intervalCentreJoinLift_apply_succAbove,
      sum_intervalJoinLengths_mul]
  · intro y
    let z := e.symm (y : IntervalCentreEuclideanSpace m d)
    have hz : z.val t = z.val (t.succAbove h) :=
      (mem_intervalCentreJoinPlane_iff hm t h hrank _).1 y.property
    let z' : Fin k → ℝ := fun i => z.val (t.succAbove i)
    have hrestore : duplicateCentre t h z' = z.val :=
      Fin.insertNth_eq_iff.mpr ⟨hz.symm, rfl⟩
    let x : IntervalCentreSpace (intervalJoinLengths m t h) (d ∘ t.succAbove) := ⟨z', by
      rw [LinearMap.mem_ker, ← intervalCentreForm_join m d t h hrank, hrestore]
      exact LinearMap.mem_ker.mp z.property⟩
    refine ⟨e' x, Subtype.ext ?_⟩
    change e (lift (e'.symm (e' x))) = y.val
    rw [LinearEquiv.symm_apply_apply]
    exact (congrArg e (Subtype.ext hrestore)).trans (e.apply_symm_apply y.val)

/-- Euclidean volume on the crossing plane is the Euclidean volume of the
joined centre space. The isometry carries open balls of equal radii. -/
theorem setIntegral_intervalCentreJoin {m d : Fin (k + 1) → ℕ} (hm : ∀ i, 0 < m i)
    (t : Fin (k + 1)) (h : Fin k) (hrank : d t = d (t.succAbove h)) (R : ℝ)
    (f : (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ → ℂ) :
    (∫ y in ball 0 R, f y) =
      ∫ x in ball 0 R, f (intervalCentreJoinIsometry hm t h hrank x) := by
  let e := intervalCentreJoinIsometry hm t h hrank
  have he : MeasurableEmbedding e :=
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hball : e ⁻¹' ball 0 R = ball 0 R := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right]
    exact Iff.of_eq (congrArg (· < R) (e.norm_map x))
  have hchange := e.measurePreserving.setIntegral_preimage_emb he f (ball 0 R)
  rw [hball] at hchange
  exact hchange.symm

end Langlands.Global.GeneralLinearResidual
