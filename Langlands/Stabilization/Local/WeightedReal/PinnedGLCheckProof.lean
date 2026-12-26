import Langlands.Stabilization.Local.WeightedReal.PinnedGLCheck

/-! # Proof of the pinned twist check for `GL₂` over `ℝ` -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.QuotientIntegration
open SimultaneousTransfer Langlands.GMFamily
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.PinnedGL

attribute [local instance] locallyOfFiniteType isAffine

/-- The map of real points induced by `adjointAt θ z` is `y ↦ z θ(y) z⁻¹`. -/
lemma map_adjointAt {G : GroupScheme (Spec (CommRingCat.of ℝ))} (θ : G ≅ G)
    (z y : rationalPoints G) :
    rationalPoints.map (adjointAt θ z).hom y = z * rationalPoints.map θ.hom y * z⁻¹ := by
  rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, FiniteOrderStableTorusReduction.constantPoint_base]
  rfl

/-- On real points the contragredient automorphism is the inverse transpose. -/
lemma points_map_contragredient (y : rationalPoints group) :
    points (rationalPoints.map (GeneralLinear.contragredientIso (Fin 2) (CommRingCat.of ℝ)).hom y) =
      GeneralLinear.matrixContragredient (Fin 2) ℝ (points y) := by
  rw [rationalPoints.map_apply]
  change GeneralLinear.glRingEquiv _ (GeneralLinear.pointsEquiv _ _ _ (y ≫ _)) = _
  rw [GeneralLinear.pointsEquiv_contragredientIso, GeneralLinear.glRingEquiv_eq_map,
    ← GeneralLinear.matrixContragredient_map]
  rfl

lemma points_twist (x : rationalPoints group) :
    points (rationalPoints.map twist.hom x) =
      J * GeneralLinear.matrixContragredient (Fin 2) ℝ (points x) * J⁻¹ := by
  rw [twist, map_adjointAt, map_mul, map_mul, map_inv, points_map_contragredient,
    MulEquiv.apply_symm_apply]

/-- The scalar matrix `c · 1` as an invertible matrix. -/
abbrev scalar (c : ℝˣ) : GL (Fin 2) ℝ :=
  Units.map (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toMonoidHom c

lemma scalar_coe (c : ℝˣ) :
    (scalar c : Matrix (Fin 2) (Fin 2) ℝ) = (c : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [scalar, Algebra.algebraMap_eq_smul_one]

lemma scalar_commute (c : ℝˣ) (g : GL (Fin 2) ℝ) : scalar c * g = g * scalar c := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalar_coe, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

lemma points_centralPoint (c : ℝˣ) : points (centralPoint c) = scalar c :=
  MulEquiv.apply_symm_apply _ _

/-- For `2 × 2` matrices, `J ᵗx⁻¹ J⁻¹ = det(x)⁻¹ x`. -/
lemma J_contragredient (x : GL (Fin 2) ℝ) :
    J * GeneralLinear.matrixContragredient (Fin 2) ℝ x * J⁻¹ =
      scalar (Matrix.GeneralLinearGroup.det x)⁻¹ * x := by
  apply Units.ext
  have hd : (x : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det x).ne_zero
    simpa using this
  have hinv : ((x⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((x : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ • (x : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have hc : (GeneralLinear.matrixContragredient (Fin 2) ℝ x : Matrix (Fin 2) (Fin 2) ℝ) =
      ((x⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).transpose := rfl
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hc, hinv, scalar_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.vecMul, dotProduct] at hd ⊢

lemma points_twist_scalar (x : rationalPoints group) :
    points (rationalPoints.map twist.hom x) =
      scalar (Matrix.GeneralLinearGroup.det (points x))⁻¹ * points x := by
  rw [points_twist, J_contragredient]

lemma entry_twist (x : rationalPoints group) (i j : Fin 2) :
    (points (rationalPoints.map twist.hom x) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((Matrix.GeneralLinearGroup.det (points x))⁻¹ : ℝˣ) : ℝ) *
        (points x : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [points_twist_scalar, Units.val_mul, scalar_coe, smul_mul_assoc, one_mul]
  rfl

lemma conj_one (x : rationalPoints group) :
    (rationalTwist twist).conj x 1 = centralPoint (Matrix.GeneralLinearGroup.det (points x))⁻¹ := by
  apply points.injective
  change points (x⁻¹ * 1 * rationalPoints.map twist.hom x) = _
  rw [map_mul, map_mul, map_one, mul_one, points_twist_scalar, points_centralPoint, map_inv,
    ← mul_assoc, ← scalar_commute, mul_assoc, inv_mul_cancel, mul_one]

/-- The `2 × 2` identity `x J ᵗx = det(x) J`. -/
lemma mul_J_transpose (x : Matrix (Fin 2) (Fin 2) ℝ) :
    x * (J : Matrix (Fin 2) (Fin 2) ℝ) * x.transpose = x.det • (J : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

lemma mem_centralizer_one_iff_det (x : rationalPoints group) :
    x ∈ (rationalTwist twist).centralizer 1 ↔
      (points x : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  change (rationalTwist twist).conj x 1 = 1 ↔ _
  rw [conj_one]
  constructor
  · intro h
    have h' := congrArg (fun y => ((points y : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) h
    simp only [points_centralPoint, scalar_coe, map_one, Units.val_one] at h'
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.one_apply_eq] at h'
    have hd := (Matrix.GeneralLinearGroup.det (points x)).ne_zero
    rw [Units.val_inv_eq_inv_val] at h'
    have : ((Matrix.GeneralLinearGroup.det (points x) : ℝˣ) : ℝ) = 1 := by
      rw [← inv_inv ((Matrix.GeneralLinearGroup.det (points x) : ℝˣ) : ℝ), h', inv_one]
    simpa using this
  · intro h
    have hu : Matrix.GeneralLinearGroup.det (points x) = 1 := Units.ext (by simpa using h)
    rw [hu, inv_one]
    apply points.injective
    rw [points_centralPoint, map_one]
    apply Units.ext
    simp

theorem pinnedGLCheck : PinnedGLCheckStatement := by
  refine ⟨points_twist, ?_, ?_, ?_, conj_one, ?_, mem_centralizer_one_iff_det, ?_⟩
  · intro x hx
    rw [entry_twist, hx, mul_zero]
  · intro x h01 h10
    exact ⟨by rw [entry_twist, h01, mul_zero], by rw [entry_twist, h10, mul_zero]⟩
  · intro b
    apply points.injective
    have hdet : Matrix.GeneralLinearGroup.det (upper b) = 1 := by
      apply Units.ext
      simp [upper, Matrix.det_fin_two]
    rw [points_twist_scalar, MulEquiv.apply_symm_apply, hdet, inv_one]
    apply Units.ext
    simp
  · intro x
    rw [mem_centralizer_one_iff_det, mul_J_transpose]
    constructor
    · intro h
      rw [h, one_smul]
    · intro h
      have h' := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 1) h
      simpa [J] using h'
  · intro D hz C E _ _ _ _ _ R a A dV _ ω hω f x
    have hp : D.point 1 = 1 := by
      rw [LeviChart.point, map_one, one_mul, hz]
    unfold equisingularDensity weightedOrbit
    split_ifs with h
    · change (ω x : ℂ) * f ((rationalTwist twist).conj x (D.point 1)) * _ = _
      rw [hp, conj_one]
    · exact absurd hω h

end Langlands.Stabilization.Local.WeightedReal.PinnedGL
