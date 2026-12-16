import Langlands.Endoscopy.Real.CompactBinaryChartStatement
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm

/-! # The circle chart of a real anisotropic binary form

Transport circle multiplication through the complex coordinate. The classification
of real-linear isometries of the complex plane identifies the determinant-one image.
-/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

namespace CompactBinary

variable {d : ℝˣ} {r : ℝ}

/-- In the inverse coordinate the imaginary part is divided by the chosen root. -/
private def coordEquiv (hr : r ^ 2 = -d.val) : Space 0 ℝ ≃ₗ[ℝ] ℂ := by
  let decode : ℂ → Space 0 ℝ := fun z => Sum.elim (fun _ => z.re) (fun _ => z.im / r)
  have h : r ≠ 0 := fun h => d.ne_zero (neg_eq_zero.mp (hr.symm.trans (by simp [h])))
  have hd (z : ℂ) : coordinate r (decode z) = z := by
    apply Complex.ext <;> simp [decode, coordinate, mul_div_cancel₀ _ h]
  exact
    { toFun := coordinate r
      invFun := decode
      map_add' := by intro v w; simp [coordinate]; ring
      map_smul' := by intro a v; simp [coordinate, Complex.real_smul]; ring
      left_inv := fun v => coordinate_injective hr (hd _)
      right_inv := hd }

private theorem pairing_coord (hr : r ^ 2 = -d.val) (v w : Space 0 ℝ) :
    pairing 0 d v w = 2 * (coordEquiv hr v * starRingEnd ℂ (coordEquiv hr w)).re := by
  change _ = 2 * (coordinate r v * starRingEnd ℂ (coordinate r w)).re
  simp [pairing, coordinate]
  ring_nf
  rw [hr]
  ring

/-- Transport a rotation through the complex coordinate. -/
private def turn (hr : r ^ 2 = -d.val) (t : Circle) : special 0 d := by
  let C := coordEquiv hr
  let f := (C.trans (rotation t).toLinearEquiv).trans C.symm
  have h (v : Space 0 ℝ) : C (f v) = (t : ℂ) * C v := C.apply_symm_apply _
  have hf : f ∈ full 0 d := by
    intro v w
    change pairing 0 d (f v) (f w) = pairing 0 d v w
    rw [pairing_coord hr, pairing_coord hr, h, h, map_mul, mul_mul_mul_comm,
      Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]
  exact ⟨⟨f, hf⟩, (LinearEquiv.det_conj (rotation t).toLinearEquiv C.symm).trans
    (linearEquiv_det_rotation t)⟩

private theorem turn_apply (hr : r ^ 2 = -d.val) (t : Circle) (v : Space 0 ℝ) :
    coordEquiv hr ((turn hr t).val.val v) = (t : ℂ) * coordEquiv hr v :=
  (coordEquiv hr).apply_symm_apply _

private theorem exists_rotation (f : ℂ ≃ₗᵢ[ℝ] ℂ) (hf : LinearEquiv.det f.toLinearEquiv = 1) :
    ∃ t : Circle, f = rotation t := by
  obtain ⟨t, ht | ht⟩ := linear_isometry_complex f
  · exact ⟨t, ht⟩
  · rw [ht] at hf
    change LinearEquiv.det ((rotation t).toLinearEquiv * Complex.conjLIE.toLinearEquiv) = 1 at hf
    rw [map_mul, linearEquiv_det_rotation, Complex.linearEquiv_det_conjLIE, one_mul] at hf
    have h : (-1 : ℝ) = 1 := congrArg Units.val hf
    norm_num at h

private theorem turn_surjective (hr : r ^ 2 = -d.val) : Function.Surjective (turn hr) := by
  intro g
  let C := coordEquiv hr
  have hn (v : Space 0 ℝ) : ‖C (g.val.val v)‖ = ‖C v‖ := by
    have h : pairing 0 d (g.val.val v) (g.val.val v) = pairing 0 d v v := g.val.property v v
    rw [coordinate_norm hr, coordinate_norm hr] at h
    rw [Complex.norm_def, Complex.norm_def]
    exact congrArg _root_.Real.sqrt (mul_left_cancel₀ (two_ne_zero (α := ℝ)) h)
  let f : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { (C.symm.trans g.val.val).trans C with
      norm_map' := fun z => by
        change ‖C (g.val.val (C.symm z))‖ = ‖z‖
        rw [hn, C.apply_symm_apply] }
  have hf : LinearEquiv.det f.toLinearEquiv = 1 :=
    (LinearEquiv.det_conj g.val.val C).trans g.property
  obtain ⟨t, ht⟩ := exists_rotation f hf
  refine ⟨t, Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => C.injective ?_))⟩
  change C ((turn hr t).val.val v) = C (g.val.val v)
  rw [turn_apply, ← rotation_apply, ← ht]
  change C (g.val.val (C.symm (C v))) = _
  rw [C.symm_apply_apply]

/-- The first basis vector represents `1`, so its image recovers the circle element. -/
private theorem first_column (hr : r ^ 2 = -d.val) (t : Circle) :
    coordEquiv hr ((turn hr t).val.val (Pi.single (.inl none) 1)) = (t : ℂ) := by
  rw [turn_apply]
  change (t : ℂ) * coordinate r (Pi.single (.inl none) 1) = _
  simp [coordinate]

private def turnEquiv (hr : r ^ 2 = -d.val) : Circle ≃* special 0 d := by
  let f : Circle →ₙ* special 0 d :=
    { toFun := turn hr
      map_mul' := by
        intro t u
        apply Subtype.ext
        apply Subtype.ext
        apply LinearEquiv.ext
        intro v
        apply (coordEquiv hr).injective
        change coordEquiv hr ((turn hr (t * u)).val.val v) =
          coordEquiv hr ((turn hr t).val.val ((turn hr u).val.val v))
        rw [turn_apply, turn_apply, turn_apply, Circle.coe_mul, mul_assoc] }
  refine MulEquiv.ofBijective f ⟨?_, turn_surjective hr⟩
  intro t u h
  apply Circle.ext
  change turn hr t = turn hr u at h
  rw [← first_column hr t, h, first_column]

private theorem continuous_turn (hr : r ^ 2 = -d.val) : Continuous (turnEquiv hr) := by
  have hm : Continuous (fun t : Circle => matrix (turn hr t).val) := by
    apply continuous_matrix
    intro i j
    have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
    have hi : Continuous (coordEquiv hr).symm :=
      (coordEquiv hr).symm.toLinearMap.continuous_of_finiteDimensional
    exact (continuous_apply i).comp (hi.comp (hc.mul
      (continuous_const (y := coordEquiv hr (Pi.single j 1)))))
  -- Pass first to the full group, then to the general linear group.
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨hm, ?_⟩
  change Continuous (fun t : Circle => ((realFullGL 0 d (turnEquiv hr t).val)⁻¹).val)
  simp_rw [← map_inv]
  change Continuous (fun t : Circle => matrix ((turnEquiv hr t)⁻¹).val)
  simp_rw [← map_inv]
  exact hm.comp continuous_inv

private theorem continuous_turn_symm (hr : r ^ 2 = -d.val) : Continuous (turnEquiv hr).symm := by
  have hm : Continuous (fun g : special 0 d => matrix g.val) := by
    have h : Continuous (realFullGL 0 d) := continuous_induced_dom
    exact Units.continuous_val.comp (h.comp continuous_subtype_val)
  have hv : Continuous (fun g : special 0 d => g.val.val (Pi.single (.inl none) 1)) :=
    continuous_pi fun i => hm.matrix_elem i (.inl none)
  have hc : Continuous (coordEquiv hr) :=
    (coordEquiv hr).toLinearMap.continuous_of_finiteDimensional
  apply continuous_induced_rng.mpr
  refine (hc.comp hv).congr ?_
  intro g
  obtain ⟨t, rfl⟩ := (turnEquiv hr).surjective g
  change coordEquiv hr ((turn hr t).val.val (Pi.single (.inl none) 1)) =
    ((turnEquiv hr).symm (turnEquiv hr t) : ℂ)
  rw [first_column, MulEquiv.symm_apply_apply]

end CompactBinary

open CompactBinary

/-- The complex coordinate identifies the special isometries of the real binary
plane with the circle, for either choice of square root of `-d`. -/
theorem compactBinaryChart : CompactBinaryChartStatement := by
  intro d r hr
  let e : Circle ≃ₜ* special 0 d :=
    ⟨turnEquiv hr, continuous_turn hr, continuous_turn_symm hr⟩
  have he : IsRotation r e := turn_apply hr
  exact ⟨e, he, fun _ hf => hf.unique hr he⟩

end Langlands.Endoscopy.Real
