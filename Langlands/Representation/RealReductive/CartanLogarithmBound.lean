import Langlands.Representation.RealReductive.UnitaryExponentialOrbitalGerm
import Langlands.Geometry.Manifold.LinearLieGroup.Exponential
import Mathlib.RingTheory.Norm.Defs
import Batteries.Tactic.OpenPrivate

/-! # A compact logarithm bound for conjugated exponentials -/

noncomputable section

set_option autoImplicit false

open Filter Topology Set NormedSpace MeasureTheory Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

open private segmentShift map_segmentShift map_unitarySegmentResolvent
  continuousOn_unitarySegmentResolvent from
  Langlands.Representation.RealReductive.UnitaryExponentialOrbitalGerm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local notation "E" => expPartialHomeomorph A

private theorem segment_log_deriv (y : A) (t : ℝ) (ht : segmentShift y t ∈ (E).target) :
    HasDerivAt (fun r => (E).symm (segmentShift y r)) (unitarySegmentResolvent y t) t := by
  let z := segmentShift y t
  let Z := (E).symm z
  have he : exp Z = z := (E).right_inv ht
  have hc : Commute Z (y - 1) := by
    by_cases h : t = 0
    · have hZ : Z = 0 := by simp [Z, z, h, segmentShift, expPartialHomeomorph_symm_one]
      rw [hZ]; exact Commute.zero_left _
    have hz : Commute Z z := he ▸ (Commute.refl Z).exp_right
    have h' := (hz.sub_right (Commute.one_right Z)).eq
    simp only [z, segmentShift, add_sub_cancel_left, mul_smul_comm, smul_mul_assoc] at h'
    exact smul_right_injective A h h'
  let W := (y - 1) * exp (-Z)
  have hw : W * z = y - 1 := by
    rw [show W = (y - 1) * exp (-Z) from rfl, mul_assoc, ← he, ← exp_add_of_commute' (Commute.refl Z).neg_left,
      neg_add_cancel, exp_zero, mul_one]
  have hW : W = unitarySegmentResolvent y t := by
    have hu : (expUnit A Z : A) = z := he
    change W = (y - 1) * Ring.inverse z
    rw [← hu, Ring.inverse_unit]; rfl
  have hL := ((contDiffOn_expPartialHomeomorph_symm A (n := 1)).contDiffAt
    ((E).open_target.mem_nhds ht)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hd : HasDerivAt (fun r : ℝ => exp (r • W) * z) (y - 1) 0 := by
    simpa [hw] using (hasDerivAt_exp_smul_const W (0 : ℝ)).mul_const z
  have hd' := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun r : ℝ => exp (r • W) * z)
    (l := (E).symm) (l' := fderiv ℝ (E).symm z) (by simpa using hL) hd
  have heq : (fun r : ℝ => (E).symm (exp (r • W) * z)) =ᶠ[𝓝 0] fun r => r • W + Z := by
    have hm : Continuous (fun r : ℝ => r • W + Z) := by fun_prop
    have h0 : (0 : ℝ) • W + Z ∈ (E).source := by simpa using (E).map_target ht
    filter_upwards [hm.continuousAt.eventually_mem ((E).open_source.mem_nhds h0)] with r hr
    have hcomm : Commute Z W := hc.mul_right (Commute.refl Z).neg_right.exp_right
    change (E).symm (exp (r • W) * z) = _
    rw [← he, ← exp_add_of_commute' (hcomm.symm.smul_left r)]
    exact (E).left_inv hr
  have hW' := (hd'.congr_of_eventuallyEq heq.symm).unique
    (((hasDerivAt_id' (0 : ℝ)).smul_const W).add_const Z)
  have hseg : HasDerivAt (segmentShift y) (y - 1) t := by
    change HasDerivAt (fun r : ℝ => 1 + r • (y - 1)) (y - 1) t
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const (y - 1)).const_add (1 : A)
  apply (hL.comp_hasDerivAt t hseg).congr_deriv
  simpa only [one_smul, hW] using hW'

private theorem integral_segment_exp (X : A) (hx : X ∈ (E).source)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, segmentShift (exp X) t ∈ (E).target)
    (e : A ≃ₐ[ℝ] A) [FiniteDimensional ℝ A] :
    ∫ t in (0 : ℝ)..1, unitarySegmentResolvent (e (exp X)) t = e X := by
  have hu (t : ℝ) (h : t ∈ uIcc (0 : ℝ) 1) : IsUnit (segmentShift (exp X) t) := by
    have h' := (E).right_inv (ht t (by simpa only [uIcc_of_le zero_le_one] using h))
    exact ⟨expUnit A ((E).symm _), h'⟩
  have hi : IntervalIntegrable (unitarySegmentResolvent (exp X)) volume 0 1 :=
    (continuousOn_unitarySegmentResolvent.comp (continuous_const.prodMk continuous_id).continuousOn
      hu).intervalIntegrable
  let L : A →L[ℝ] A := e.toLinearMap.toContinuousLinearMap
  have hd (t : ℝ) (h : t ∈ uIcc (0 : ℝ) 1) := segment_log_deriv (exp X) t
    (ht t (by simpa only [uIcc_of_le zero_le_one] using h))
  calc
    _ = ∫ t in (0 : ℝ)..1, L (unitarySegmentResolvent (exp X) t) :=
      intervalIntegral.integral_congr fun t h => (map_unitarySegmentResolvent e.toAlgHom (hu t h)).symm
    _ = L X := by
      rw [L.intervalIntegral_comp_comm hi, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      have h1 : (E).symm (exp X) = X := (E).left_inv hx
      simp [segmentShift, h1, expPartialHomeomorph_symm_one]

variable [FiniteDimensional ℝ A]

omit [CompleteSpace A] in
theorem continuous_descent_norm : Continuous (Algebra.norm ℝ : A → ℝ) := by
  let b := Module.finBasis ℝ A
  rw [show (Algebra.norm ℝ : A → ℝ) = fun x => (Algebra.leftMulMatrix b x).det from
    funext (Algebra.norm_eq_matrix_det b)]
  exact (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional.matrix_det

omit [CompleteSpace A] in
theorem isUnit_of_descent_norm_ne_zero {x : A} (hx : Algebra.norm ℝ x ≠ 0) : IsUnit x :=
  (Algebra.lmul_isUnit_iff (R := ℝ)).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hx))

omit [CompleteSpace A] [FiniteDimensional ℝ A] in
theorem descent_norm_equiv (e : A ≃ₐ[ℝ] A) (x : A) : Algebra.norm ℝ (e x) = Algebra.norm ℝ x :=
  (Algebra.norm_eq_of_equiv_equiv (RingEquiv.refl ℝ) e.toRingEquiv
    (RingHom.ext fun t => (e.commutes t).symm) x).symm

/-- Conjugates of small logarithms stay bounded as long as their exponentials stay
in a fixed compact set. -/
theorem exists_bound_log_conjugates {K : Set A} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ᶠ X in 𝓝 (0 : A), ∀ e : A ≃ₐ[ℝ] A, e (exp X) ∈ K → ‖e X‖ ≤ B := by
  let S := fun p : A × ℝ => segmentShift (exp p.1) p.2
  have hS : Continuous S := by
    have hexp := (contDiff_exp A (n := 0)).continuous
    unfold S segmentShift
    fun_prop
  let U := (E).target ∩ {z : A | 1 / 2 < Algebra.norm ℝ z}
  have hU : IsOpen U := (E).open_target.inter (isOpen_lt continuous_const continuous_descent_norm)
  have h1 : (1 : A) ∈ U := ⟨one_mem_expPartialHomeomorph_target A, by simp; norm_num⟩
  have hsub : ({0} : Set A) ×ˢ Icc (0 : ℝ) 1 ⊆ S ⁻¹' U := by
    rintro ⟨X,t⟩ ⟨hX, _⟩
    change S (X,t) ∈ U
    rw [show X = 0 from hX]
    simpa [S, segmentShift] using h1
  obtain ⟨V, W, hV, _, hV0, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (hU.preimage hS) hsub
  let D : Set A := ⋂ t : Icc (0 : ℝ) 1, {y : A | 1 / 2 ≤ Algebra.norm ℝ (segmentShift y t)}
  have hD : IsClosed D := isClosed_iInter fun t => isClosed_le continuous_const
    (continuous_descent_norm.comp (by unfold segmentShift; fun_prop))
  have hC : IsCompact (K ∩ D) := hK.inter_right hD
  have hi : (K ∩ D) ×ˢ Icc (0 : ℝ) 1 ⊆ {p : A × ℝ | IsUnit (segmentShift p.1 p.2)} := by
    intro p hp
    apply isUnit_of_descent_norm_ne_zero
    exact ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (mem_iInter.mp hp.1.2 ⟨p.2,hp.2⟩)).ne'
  obtain ⟨B,hB⟩ := (hC.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_unitarySegmentResolvent.mono hi)
  refine ⟨B, ?_⟩
  filter_upwards [hV.mem_nhds (hV0 (mem_singleton _)),
    (E).open_source.mem_nhds (zero_mem_expPartialHomeomorph_source A)] with X hX hx e he
  have ht (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : segmentShift (exp X) t ∈ U :=
    hVW (show (X,t) ∈ V ×ˢ W from ⟨hX, hW h⟩)
  have hD' : e (exp X) ∈ D := by
    apply mem_iInter.mpr
    intro t
    change 1 / 2 ≤ Algebra.norm ℝ (segmentShift (e (exp X)) t)
    rw [← show e (segmentShift (exp X) t) = segmentShift (e (exp X)) t from
      map_segmentShift e.toAlgHom _ _, descent_norm_equiv]
    exact (ht t t.2).2.le
  rw [← integral_segment_exp X hx (fun t h => (ht t h).1) e]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := B) (f := unitarySegmentResolvent (e (exp X))) fun t h =>
      hB (e (exp X), t) ⟨⟨he,hD'⟩, by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc h⟩
  simpa using h

end Langlands.RealReductive.RealReductiveGroup
