import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Real.TemperedParameter.ResidualCocycle
import Langlands.Endoscopy.Real.TemperedParameter.Even

/-! # The residual even orthogonal cocycle in antidiagonal coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter EvenOrthogonal EvenMonomial
open GenericIntertwining ClassicalAdjoint
open scoped _root_.Matrix

namespace EvenCoordinates

variable (m : ℕ)

private abbrev axis : Index m ≃ Fin (2 * (m+1)) := MatrixModel.Comparison.coordEquiv m

theorem axis_rev (x : Index m) : (axis m x).rev = axis m x.swap := by
  apply Fin.ext
  rw [Fin.val_rev]
  change 2 * (m+1) - (position m x + 1) = position m x.swap
  rcases x with (_ | i) | (_ | i) <;> simp [position] <;> omega

/-- First split the middle plane, then use the antidiagonal numbering. -/
def coords : Space m ℂ ≃ₗ[ℂ] (Fin (2 * (m+1)) → ℂ) :=
  (toSplit m).trans (LinearEquiv.funCongrLeft ℂ ℂ (axis m).symm)

theorem coords_axis (x : Space m ℂ) (i : Index m) : coords m x (axis m i) = toSplit m x i := by
  change toSplit m x ((axis m).symm (axis m i)) = _
  rw [Equiv.symm_apply_apply]

/-- Change from the standard image of `StandardClassical` to the pinned coordinates. -/
def changeGL : ComplexGL (2 * (m+1)) :=
  glEquiv m ((coords m).trans (orthogonalBasis m).equivFun.symm)

/-- Matrix of an orthogonal transformation in the antidiagonal model. -/
def mat : full m (1 : ℂˣ) →* ComplexGL (2 * (m+1)) :=
  (MulAut.conj (changeGL m)).toMonoidHom.comp (orthogonalGL m)

theorem mat_eq (q : full m (1 : ℂˣ)) :
    mat m q = changeGL m * orthogonalGL m q * (changeGL m)⁻¹ := rfl

theorem changeGL_mulVec (x : Space m ℂ) :
    (changeGL m).val *ᵥ (orthogonalBasis m).equivFun x = coords m x := by
  rw [changeGL, ← glEquiv_equivFun, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem mat_mulVec (q : full m (1 : ℂˣ)) (x : Space m ℂ) :
    (mat m q).val *ᵥ coords m x = coords m (q.val x) := by
  rw [← changeGL_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, mat_eq, inv_mul_cancel_right,
    Units.val_mul, ← Matrix.mulVec_mulVec, orthogonalGL_eq, ← glEquiv_equivFun, changeGL_mulVec]

abbrev anti : Matrix (Fin (2 * (m+1))) (Fin (2 * (m+1))) ℂ := ClassicalAdjoint.gram .even (m+1)

theorem anti_mulVec (x : Fin (2 * (m+1)) → ℂ) (i : Fin (2 * (m+1))) :
    (anti m *ᵥ x) i = x i.rev := by
  change (∑ j, (if j = i.rev then (1 : ℂ) else 0) * x j) = _
  simp

theorem pairing_coords (x y : Space m ℂ) :
    coords m x ⬝ᵥ (anti m *ᵥ coords m y) = pairing m (1 : ℂˣ) x y := by
  rw [pairing_eq, dotProduct, ← Equiv.sum_comp (axis m)]
  simp only [anti_mulVec, axis_rev, coords_axis, splitForm]

theorem mat_isometry (q : full m (1 : ℂˣ)) :
    (mat m q).valᵀ * anti m * (mat m q).val = anti m := by
  have h (u v : Fin (2 * (m+1)) → ℂ) :
      u ⬝ᵥ (((mat m q).valᵀ * anti m * (mat m q).val) *ᵥ v) = u ⬝ᵥ (anti m *ᵥ v) := by
    obtain ⟨x, rfl⟩ := (coords m).surjective u
    obtain ⟨y, rfl⟩ := (coords m).surjective v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, mat_mulVec, mat_mulVec, pairing_coords, pairing_coords]
    exact q.property x y
  ext i j
  simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul] using! h (Pi.single i 1) (Pi.single j 1)

theorem mat_det (q : full m (1 : ℂˣ)) :
    Matrix.GeneralLinearGroup.det (mat m q) = det m (1 : ℂˣ) q := by
  rw [mat_eq, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have hd (g : ComplexGL (2 * (m+1))) :
      LinearEquiv.det ((glEquiv m).symm g) = Matrix.GeneralLinearGroup.det g := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact LinearMap.det_toLin (orthogonalBasis m) g.val
  rw [← hd, orthogonalGL_eq, MulEquiv.symm_apply_apply]
  rfl

theorem mat_mem (g : dual m) : mat m g.val ∈ ClassicalAdjoint.group .even (m+1) := by
  have hd : Matrix.GeneralLinearGroup.det (mat m g.val) = 1 := (mat_det m g.val).trans g.property
  exact fun _ => ⟨mat_isometry m g.val, congrArg Units.val hd⟩

abbrev swap : Equiv.Perm (Fin (2 * (m+1))) := middle .even (m+1)

theorem swap_eq : swap m = Equiv.swap (axis m (.inl none)) (axis m (.inr none)) := by
  have h : m + 1 < ClassicalAdjoint.size .even (m+1) := by
    change m + 1 < 2 * (m+1)
    omega
  rw [swap, middle, dite_eq_left h]
  rfl

theorem swap_axis (i : Index m) : swap m (axis m i) =
    axis m (Equiv.swap (.inl none) (.inr none) i) := by
  simp [swap_eq, Equiv.swap_apply_def, apply_ite (axis m)]

theorem coords_reflect (v : Space m ℂ) (i : Fin (2 * (m+1))) :
    coords m (reflect m ℂ v) i = coords m v (swap m i) := by
  obtain ⟨k, rfl⟩ := (axis m).surjective i
  rw [swap_axis, coords_axis, coords_axis]
  change splitCoord m (reflect m ℂ v) k = splitCoord m v _
  rcases k with (_ | l) | (_ | l) <;> simp [splitCoord, reflect, Equiv.swap_apply_def, sub_eq_add_neg]

theorem epsilon_apply (i j : Fin (2 * (m+1))) :
    (mat m (epsilon m 1)).val i j = if swap m i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ := (coords m).surjective (Pi.single j 1)
  have h := mat_mulVec m (epsilon m 1) v
  rw [hv, Matrix.mulVec_single_one] at h
  have he := congrFun h i
  change (mat m (epsilon m 1)).val i j = coords m (reflect m ℂ v) i at he
  rw [he, coords_reflect, hv, Pi.single_apply]

theorem epsilon_inv : (epsilon m (1 : ℂˣ))⁻¹ = epsilon m (1 : ℂˣ) := by
  apply inv_eq_of_mul_eq_one_right
  exact Subtype.ext (LinearEquiv.ext (reflect m ℂ).left_inv)

theorem epsilon_conj (g : ComplexGL (2 * (m+1))) :
    (mat m (epsilon m 1) * g * (mat m (epsilon m 1))⁻¹).val =
      twistGroup (k := .even) (n := m+1) .orthogonal g := by
  rw [← map_inv, epsilon_inv]
  have h (j k : Fin (2 * (m+1))) : swap m k = j ↔ k = swap m j := by
    rw [swap_eq]
    exact Equiv.swap_apply_eq_iff
  ext i j
  change ((mat m (epsilon m 1)).val * g.val * (mat m (epsilon m 1)).val) i j =
      g.val (swap m i) (swap m j)
  have hp (a b : Fin (2 * (m+1))) : ((mat m (epsilon m 1)).val * g.val) a b =
      g.val (swap m a) b := by simp [Matrix.mul_apply, epsilon_apply]
  rw [Matrix.mul_apply]
  simp [hp, epsilon_apply, h]

variable {m} {η : Bool}

/-- Component character as a function of the Weil coset. -/
def sign (η b : Bool) : ℤˣ := if η && b then -1 else 1

theorem discriminant (w : RealWeil) :
    (evenStandard m η).discriminant w = sign η w.parity := by
  change realDiscriminant (evenSign η) (evenRoot η) (evenRoot_sq η) w = _
  cases hw : w.parity
  · rw [eq_ofComplex w hw, EvenDatum.realDiscriminant_ofComplex]
    simp [sign]
  · rw [eq_ofComplex_mul_j w hw, map_mul, EvenDatum.realDiscriminant_ofComplex, one_mul,
      realDiscriminant_j]
    cases η <;> norm_num [evenSign, sign]

/-- Matrix coordinate of the connected-dual part of a section. -/
def left (φ : StandardParameter (evenStandard m η)) (w : RealWeil) : ComplexGL (2 * (m+1)) :=
  mat m ((φ.sectionMap.val w).left : dual m).val

theorem left_mul (φ : StandardParameter (evenStandard m η)) (w v : RealWeil) :
    left φ (w * v) = left φ w *
      (mat m (component m 1 (sign η w.parity)) * left φ v *
        (mat m (component m 1 (sign η w.parity)))⁻¹) := by
  have hp : (φ.sectionMap.val w).right = w := DFunLike.congr_fun φ.sectionMap.property w
  unfold left
  rw [map_mul, SemidirectProduct.mul_left, hp, ← discriminant (m := m), ← map_inv,
    ← map_mul, ← map_mul, ← map_mul]
  rfl

theorem left_cocycle (φ : StandardParameter (evenStandard m η)) (w v : RealWeil) :
    (left φ (w * v)).val = (left φ w).val * (if w.parity = false then (left φ v).val else
      twistGroup (k := .even) (n := m+1) (if η then .orthogonal else .split) (left φ v)) := by
  rw [left_mul, Units.val_mul]
  cases hw : w.parity
  · simp [sign]
  · cases η
    · simp [sign, twistGroup]
    · have he : component m (1 : ℂˣ) (sign true true) = epsilon m 1 := by
        simp [component, sign]
      rw [he, epsilon_conj]
      rfl

/-- A fixed change of basis followed by removal of the component factor. -/
def extract (m : ℕ) (η : Bool) (p : ComplexGL (2 * (m+1)) × Bool) : ComplexGL (2 * (m+1)) :=
  changeGL m * p.1 * (changeGL m)⁻¹ * (mat m (component m 1 (sign η p.2)))⁻¹

theorem continuous_extract : Continuous (extract m η) := by
  have h : Continuous (fun b => mat m (component m 1 (sign η b))) := continuous_of_discreteTopology
  exact ((continuous_const.mul continuous_fst).mul continuous_const).mul (h.comp continuous_snd).inv

theorem left_eq (φ : StandardParameter (evenStandard m η)) (w : RealWeil) :
    left φ w = extract m η (φ.toGL.val w, w.parity) := by
  have hp : (φ.sectionMap.val w).right = w := DFunLike.congr_fun φ.sectionMap.property w
  have hs : φ.toGL.val w = orthogonalGL m (((φ.sectionMap.val w).left : dual m).val *
      component m 1 ((evenStandard m η).discriminant w)) := by
    have ht : φ.toGL.val w = orthogonalGL m (((φ.sectionMap.val w).left : dual m).val *
        component m 1 ((evenStandard m η).discriminant (φ.sectionMap.val w).right)) := rfl
    rw [hp] at ht
    exact ht
  unfold extract
  dsimp only
  rw [hs, discriminant, ← mat_eq, map_mul, mul_inv_cancel_right]
  rfl

theorem left_continuous (φ : StandardParameter (evenStandard m η)) : Continuous (left φ) := by
  have hc : Continuous (fun w => φ.toGL.val w) := φ.admissible.2.1
  rw [funext (left_eq φ)]
  exact continuous_extract.comp (hc.prodMk RealWeil.continuous_parity)

theorem left_bounded (φ : StandardParameter (evenStandard m η)) : BoundedOnWeil (left φ) := by
  have hb : IsCompact (closure (Set.range (fun w => φ.toGL.val w))) := φ.bounded
  have hk := (hb.prod (isCompact_univ (X := Bool))).image (continuous_extract (m := m) (η := η))
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨w, rfl⟩
  exact ⟨(φ.toGL.val w, w.parity), ⟨subset_closure ⟨w, rfl⟩, Set.mem_univ _⟩, (left_eq φ w).symm⟩

end EvenCoordinates

/-- Pinned residual cocycle of a bounded even special orthogonal section, including rank one. -/
def evenCocycle {m : ℕ} {η : Bool} (φ : StandardParameter (evenStandard m η)) :
    ResidualCocycle .even (m+1) (if η then .orthogonal else .split) where
  toFun := EvenCoordinates.left φ
  continuous := EvenCoordinates.left_continuous φ
  bounded := EvenCoordinates.left_bounded φ
  dual w := EvenCoordinates.mat_mem m (φ.sectionMap.val w).left
  cocycle := EvenCoordinates.left_cocycle φ

end Langlands.Endoscopy.Real.TemperedParameter
