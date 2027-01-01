import Langlands.Stabilization.Descent.UnitaryChart

/-! # The unitary change of basis and descent of the twisted origin -/

noncomputable section
open Matrix hiding J
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open TwistedElliptic

namespace UnitaryOrbit

private theorem root_ne_zero {a : K} (ha : a ^ 4 = -1) : a ≠ 0 := by
  rintro rfl
  simp at ha

private theorem det_J : J.det = 1 := by
  norm_num [J, d, S, det_mul, det_diagonal, Fin.prod_univ_succ, det_succ_row_zero,
    Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]

private theorem unit_J : IsUnit J := by
  rw [Matrix.isUnit_iff_isUnit_det, det_J]
  exact isUnit_one

private theorem R_mul_J (a : K) : R a * J = a • P := by
  rw [R, mul_assoc, Matrix.nonsing_inv_mul _ (det_J.symm ▸ isUnit_one), mul_one]

private theorem det_R {a : K} (ha : a ^ 4 = -1) : (R a).det = 1 := by
  have h := congrArg Matrix.det (R_mul_J a)
  simpa [det_mul, det_J, det_smul, ha, P, det_diagonal, Fin.prod_univ_succ] using h

private theorem d_mul_J : d * J = S := by
  have hd : d * d = 1 := by
    rw [d, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [J, ← mul_assoc, hd, one_mul]

set_option maxHeartbeats 800000 in
private theorem det_g {a : K} (ha : a ^ 4 = -1) : (g a).det = 1 := by
  have h := root_ne_zero ha
  simp [g, det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
private theorem gram_g {a : K} (ha : a ^ 4 = -1) : g a * (a • P) * (g a)ᵀ = S := by
  have h := root_ne_zero ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, P, S, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul_diagonal] <;>
    field_simp <;> ring_nf <;> norm_num [ha, show a ^ 5 = -a by rw [pow_succ, ha, neg_one_mul]]

private theorem map_R (σ : Gal ℚ) (a : K) : (R a).map σ = R (σ a) := by
  have hJ : J.map σ = J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, d, S]
  have hP : (a • P).map σ = σ a • P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  apply unit_J.mul_right_cancel
  calc
    _ = (R a).map σ * J.map σ := by rw [hJ]
    _ = (R a * J).map σ := (σ.toRingHom.mapMatrix.map_mul _ _).symm
    _ = _ := by rw [R_mul_J, hP, R_mul_J]

private theorem rescale_R {a : K} (ha : a ≠ 0) (b : K) : (b / a) • R a = R b := by
  apply unit_J.mul_right_cancel
  rw [Matrix.smul_mul, R_mul_J, R_mul_J, smul_smul, div_mul_cancel₀ _ ha]

namespace Chart
variable (C : Chart)

theorem m_iso (t : Geom C.G) : C.m (geomIso C.D.groupIso t) = C.ρ t := by
  change C.ρ ((geomIso C.D.groupIso).symm (geomIso C.D.groupIso t)) = _
  rw [MulEquiv.symm_apply_apply]

theorem m_origin : C.m C.D.origin = R C.a := C.origin

theorem m_injective : Function.Injective C.m :=
  C.injective.comp (geomIso C.D.groupIso).symm.injective

theorem det_m (t : Geom C.L.group) : (C.m t).det = 1 := C.det _

theorem m_onto (X : Mat) (hX : X.det = 1) : ∃ t, C.m t = X := by
  obtain ⟨t, ht⟩ := C.onto X hX
  exact ⟨_, (C.m_iso t).trans ht⟩

private theorem unit_R : IsUnit (R C.a) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_R C.fourth]
  exact isUnit_one

/-- Right multiplication by `J` converts twisted conjugation to congruence. -/
theorem m_conj_mul_J (x y : Geom C.L.group) :
    C.m ((geomChart C.L.twist).conj x⁻¹ y) * J = C.m x * (C.m y * J) * (C.m x)ᵀ := by
  have hp : C.m (geomAut C.L.twist x) * J * (C.m x)ᵀ = J := C.pinned x
  have he : (geomChart C.L.twist).conj x⁻¹ y * geomAut C.L.twist x = x * y := by
    change (x⁻¹)⁻¹ * y * geomAut C.L.twist x⁻¹ * geomAut C.L.twist x = _
    rw [inv_inv, map_inv, inv_mul_cancel_right]
  calc
    _ = C.m ((geomChart C.L.twist).conj x⁻¹ y) *
        (C.m (geomAut C.L.twist x) * J * (C.m x)ᵀ) := by rw [hp]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← map_mul, he, map_mul, mul_assoc _ _ J]

/-- Every lift of the change of basis realizes the same diagonal endpoint. -/
theorem m_q_of_m_eq_g {x : Geom C.L.group} (hx : C.m x = g C.a) : C.m (C.q x) = d := by
  have h1 : C.D.phi (geometricPoint 1) = C.D.origin := by
    simp only [TwistedInnerForm.phi, chartMap, geometricPoint, map_one, one_mul]
  apply unit_J.mul_right_cancel
  rw [q, TwistedInnerForm.translate, h1, C.m_conj_mul_J, C.m_origin, R_mul_J, hx,
    gram_g C.fourth, d_mul_J]

theorem lift_g : ∃ x, C.m x = g C.a ∧ C.m (C.q x) = d := by
  obtain ⟨x, hx⟩ := C.m_onto _ (det_g C.fourth)
  exact ⟨_, hx, C.m_q_of_m_eq_g hx⟩

private theorem descent (σ : Gal ℚ) (t : Geom C.L.group) :
    C.ρ (σ • (geomIso C.D.groupIso).symm t) * C.m (C.D.u σ) =
      C.m (C.D.u σ) * C.m (σ • t) := by
  rw [← C.m_iso, C.D.group_descent, MulEquiv.apply_symm_apply, ← map_mul,
    inv_mul_cancel_right, map_mul]

/-- The Galois action after removing the group cochain. -/
theorem m_smul (σ : Gal ℚ) (t : Geom C.L.group) :
    (¬ outer C.a σ → C.m (σ • t) = (C.m t).map σ) ∧
      (outer C.a σ → C.m (σ • t) * J * ((C.m t).map σ)ᵀ = J) := by
  have hd := C.descent σ t
  have ha := C.action σ ((geomIso C.D.groupIso).symm t)
  constructor
  · intro h
    rw [(C.cochain σ).1 h, map_one, mul_one, one_mul] at hd
    exact hd.symm.trans (ha.1 h)
  · intro h
    rw [(C.cochain σ).2 h, C.m_origin] at hd
    apply C.unit_R.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc, ← hd, mul_assoc _ _ J, R_mul_J,
      Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun X : Mat => C.a • X) (ha.2 h)

/-- The descent law at the rational identity, in matrix coordinates. -/
private theorem origin_descent (σ : Gal ℚ) :
    C.m (C.D.z σ) * (R C.a * J) =
      C.m (C.D.u σ) * (C.m (σ • C.D.origin) * J) * (C.m (C.D.u σ))ᵀ := by
  have hd := C.D.space_descent σ 1
  simp only [chartMap, smul_one, map_one, one_mul] at hd
  rw [← C.m_conj_mul_J, ← eq_inv_mul_iff_mul_eq.mp hd, map_mul, C.m_origin, mul_assoc]

/-- The central scalar before taking coinvariants. -/
theorem m_z (σ : Gal ℚ) : C.m (C.D.z σ) = shift C.a σ • (1 : Mat) := by
  have hd := C.origin_descent σ
  have ha := root_ne_zero C.fourth
  apply (C.unit_R.mul unit_J).mul_right_cancel
  rw [hd, Matrix.smul_mul, one_mul]
  by_cases h : outer C.a σ
  · have hp := (C.m_smul σ C.D.origin).2 h
    rw [C.m_origin, map_R] at hp
    have hb := (map_ne_zero σ).mpr ha
    rw [(C.cochain σ).2 h, C.m_origin, mul_assoc, shift, ite_eq_left h]
    have hs : (R C.a)ᵀ = (C.a / σ C.a) • (R (σ C.a))ᵀ := by
      rw [← transpose_smul, rescale_R hb]
    rw [hs, Matrix.mul_smul, hp, Matrix.mul_smul]
  · rw [(C.cochain σ).1 h, map_one, one_mul, transpose_one, mul_one,
      (C.m_smul σ C.D.origin).1 h, C.m_origin, map_R, shift, ite_eq_right h,
      ← Matrix.smul_mul, rescale_R ha]

open Classical in
theorem shift_sq (σ : Gal ℚ) : shift C.a σ ^ 2 = if outer C.a σ then -1 else 1 := by
  have ha := root_ne_zero C.fourth
  have hs : (σ C.a ^ 2) ^ 2 = (C.a ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, show 2 * 2 = 4 by rfl, ← map_pow, C.fourth, map_neg, map_one]
  by_cases h : outer C.a σ
  · have hn : σ C.a ^ 2 ≠ C.a ^ 2 := by simpa only [outer, map_pow] using h
    have he := (eq_or_eq_neg_of_sq_eq_sq _ _ hs).resolve_left hn
    rw [shift, ite_eq_left h, ite_eq_left h, div_pow, he, div_neg_eq_neg_div, div_self (pow_ne_zero _ ha)]
  · have he : σ C.a ^ 2 = C.a ^ 2 := by simpa only [outer, map_pow, not_not] using h
    rw [shift, ite_eq_right h, ite_eq_right h, div_pow, he, div_self (pow_ne_zero _ ha)]

end Chart
end UnitaryOrbit

open UnitaryOrbit

/-- The determinant-one basis change and the two Galois branches in every pinned chart. -/
theorem unitaryTransport : UnitaryTransportStatement := by
  refine ⟨fun a ha => ⟨det_R ha, R_mul_J a, det_g ha, gram_g ha, d_mul_J⟩, ?_⟩
  exact fun C => ⟨C.lift_g, fun σ => ⟨C.m_smul σ, C.m_z σ, C.shift_sq σ⟩⟩

end Langlands.Stabilization.Descent
