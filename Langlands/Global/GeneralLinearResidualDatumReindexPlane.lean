import Langlands.Global.GeneralLinearResidualDatumInsertion

/-! # Interval permutations preserve the grouped integral -/
noncomputable section
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b) (e : Equiv.Perm (Fin D.k))

/-- Pull the interval centres back along the change of order. -/
def reindexCentre : D.Centre ≃ₗ[ℝ] (D.reindex e).Centre where
  toFun x := ⟨x.val ∘ e, by
    have hx := x.property
    rw [LinearMap.mem_ker, intervalCentreForm_apply] at hx ⊢
    exact (Equiv.sum_comp e (fun i => ((D.m i * D.d i : ℕ) : ℝ) * x.val i)).trans hx⟩
  invFun y := ⟨y.val ∘ e.symm, by
    have hy := y.property
    rw [LinearMap.mem_ker, intervalCentreForm_apply] at hy ⊢
    let z : Fin D.k → ℝ := y.val
    change ∑ i, ((D.m i * D.d i : ℕ) : ℝ) * (z ∘ e.symm) i = 0
    rw [← Equiv.sum_comp e (fun i => ((D.m i * D.d i : ℕ) : ℝ) * (z ∘ e.symm) i)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact hy⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (e.apply_symm_apply i))
  right_inv y := Subtype.ext (funext fun i => congrArg y.val (e.symm_apply_apply i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reindexCentre_apply (x : D.Centre) (i : Fin D.k) :
    (D.reindexCentre e x).val i = x.val (e i) := rfl

/-- Euclidean change of coordinates for the imaginary directions of the plane. -/
def reindexImaginary : IntervalCentreEuclideanSpace D.m D.d ≃ₗᵢ[ℝ]
    IntervalCentreEuclideanSpace (D.reindex e).m (D.reindex e).d := by
  let B := D.reindex e
  let u := intervalCentreEuclideanEquiv D.m D.d D.hm
  let v := intervalCentreEuclideanEquiv B.m B.d B.hm
  refine { toLinearEquiv := (u.symm.trans (D.reindexCentre e)).trans v, norm_map' := ?_ }
  intro y
  obtain ⟨x, rfl⟩ := u.surjective y
  change ‖v (D.reindexCentre e (u.symm (u x)))‖ = ‖u x‖
  rw [LinearEquiv.symm_apply_apply]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [u, v, norm_sq_intervalCentreEuclideanEquiv]
  exact Equiv.sum_comp e (fun i => (D.m i : ℝ) * x.val i ^ 2)

theorem planeParameter_reindex (x : D.Centre) (w : IntervalCentreEuclideanSpace D.m D.d) :
    (D.reindex e).planeParameter (D.reindexCentre e x) (D.reindexImaginary e w) =
      D.planeParameter x w := by
  let B := D.reindex e
  let u := intervalCentreEuclideanEquiv D.m D.d D.hm
  let v := intervalCentreEuclideanEquiv B.m B.d B.hm
  have h : v.symm (D.reindexImaginary e w) = D.reindexCentre e (u.symm w) :=
    v.symm_apply_apply (D.reindexCentre e (u.symm w))
  funext a
  let f (p : Σ i, Fin (D.m i)) :=
    intervalArray (D.m p.1) ((x.val p.1 : ℂ) + (u.symm w).val p.1 * Complex.I) p.2
  change intervalArray (B.m (B.slots a).1) (((D.reindexCentre e x).val (B.slots a).1 : ℂ) +
    (v.symm (D.reindexImaginary e w)).val (B.slots a).1 * Complex.I) (B.slots a).2 = f (D.slots a)
  rw [h]
  exact congrArg f (D.slots_reindex e a)

/-- The grouped integral does not depend on the enumeration of intervals. -/
theorem groupedEntry_reindex (x : D.Centre) (T : (Fin b → ℝ) → (Fin b → ℝ) → (Fin b → ℂ) → ℂ) :
    (D.reindex e).groupedEntry (D.reindexCentre e x) T = D.groupedEntry x T := by
  have hm : MeasurableEmbedding (D.reindexImaginary e) :=
    (D.reindexImaginary e).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  funext y z
  unfold groupedEntry groupedPlanePairing
  rw [← (D.reindexImaginary e).measurePreserving.integral_comp hm]
  simp only [planeParameter_reindex]

variable {D e} {x : D.Centre} {t : ℕ} {R η : ℝ}

theorem SeparatedModHalf.reindex (hx : D.SeparatedModHalf x univ) (e : Equiv.Perm (Fin D.k)) :
    (D.reindex e).SeparatedModHalf (D.reindexCentre e x) univ := by
  intro i _ j _ n he
  exact e.injective (hx (e i) trivial (e j) trivial n he)

/-- An arbitrary change of order in the tail preserves admissibility. -/
theorem IsAdmissibleCentre.reindex (hx : D.IsAdmissibleCentre x t R η)
    (he : ∀ i : Fin D.k, i.val < t → e i = i) :
    (D.reindex e).IsAdmissibleCentre (D.reindexCentre e x) t R η := by
  have ht (i : Fin D.k) (hi : t ≤ i.val) : t ≤ (e i).val := by
    by_contra! h
    have := e.injective (he _ h)
    omega
  constructor
  · intro i j hij hi
    change R < x.val (e i) - x.val (e j)
    rw [he i hi]
    apply hx.1 i _ _ hi
    by_cases hj : j.val < t
    · rwa [he j hj]
    · exact Fin.lt_def.mpr (lt_of_lt_of_le hi (ht j (le_of_not_gt hj)))
  · intro i j hi hj
    exact hx.2 _ _ (ht i hi) (ht j hj)

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
