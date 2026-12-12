import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent
import Batteries.Tactic.OpenPrivate

/-! # Relative discriminants on regular Levi fibres -/

noncomputable section

set_option autoImplicit false

open private offBlockEntries from Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (C : SimilitudeModel F n)
  (P : StandardLeviShape C.unitary)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem offBlockProjection_mul_left (A X : C.unitary.R)
    (hA : ∀ w i j, (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
      A w i j = 0) :
    C.offBlockProjection P (A * X) = A * C.offBlockProjection P X := by
  funext w i j
  change (if (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
    then 0 else (A w * X w) i j) = (A w * offBlockEntries C P X w) i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
  · simp only [hij, ite_true]
    rw [Finset.sum_eq_zero]
    intro k _
    by_cases hik : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock k
    · simp [offBlockEntries, hik.symm.trans hij]
    · simp [hA w i k hik]
  · simp only [hij, ite_false]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock k
    · have hkj : (P.blocks w).coordinateBlock k ≠ (P.blocks w).coordinateBlock j :=
        fun h => hij (hik.trans h)
      simp [offBlockEntries, hkj]
    · simp [hA w i k hik]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem offBlockProjection_mul_right (A X : C.unitary.R)
    (hA : ∀ w i j, (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
      A w i j = 0) :
    C.offBlockProjection P (X * A) = C.offBlockProjection P X * A := by
  funext w i j
  change (if (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
    then 0 else (X w * A w) i j) = (offBlockEntries C P X w * A w) i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
  · simp only [hij, ite_true]
    rw [Finset.sum_eq_zero]
    intro k _
    by_cases hkj : (P.blocks w).coordinateBlock k = (P.blocks w).coordinateBlock j
    · simp [offBlockEntries, hij.trans hkj.symm]
    · simp [hA w k j hkj]
  · simp only [hij, ite_false]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hkj : (P.blocks w).coordinateBlock k = (P.blocks w).coordinateBlock j
    · have hik : (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock k :=
        fun h => hij (h.trans hkj)
      simp [offBlockEntries, hik]
    · simp [hA w k j hkj]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem block_frame_entries (h : C.H)
    (hP : ∀ w, MulEquiv.piUnits h w ∈ (P.blocks w).leviSubgroup (C.unitary.B w)) :
    ∀ w i j, (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
      h.val w i j = 0 := by
  intro w i j hij
  let B := P.blocks w
  have hw := (mem_leviSubgroup_iff_offBlock_eq_zero B (MulEquiv.piUnits h w)).1 (hP w)
  obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
  apply hw k l a b
  simpa only [B, GeneralLinear.BlockShape.coordinateBlock, Equiv.symm_apply_apply] using hij

/-- Conjugating two Levi elements by a block-diagonal frame preserves the relative
absolute discriminant, since it intertwines both the adjoint operator and the
projection onto off-block entries. -/
theorem relativeDiscriminantAbs_eq_of_blockConj (m y : C.standardLevi P) (h : C.H)
    (hP : ∀ w, MulEquiv.piUnits h w ∈ (P.blocks w).leviSubgroup (C.unitary.B w))
    (hy : MulAut.conj h (C.matrixUnit m.val) = C.matrixUnit y.val) :
    C.relativeDiscriminantAbs P y = C.relativeDiscriminantAbs P m := by
  let A := C.unitary.R
  let Ad : A ≃ₗ[F] A :=
    { toLinearMap := LinearMap.mulLeftRight F (h.val, (h⁻¹).val)
      invFun := fun X => (h⁻¹ : C.H).val * X * h.val
      left_inv := fun X => by simp [mul_assoc]
      right_inv := fun X => by simp [mul_assoc] }
  have hInv (w : C.unitary.W) :
      MulEquiv.piUnits h⁻¹ w ∈ (P.blocks w).leviSubgroup (C.unitary.B w) := by
    change ((MulEquiv.piUnits h)⁻¹) w ∈ _
    exact Subgroup.inv_mem _ (hP w)
  have hAd (X : A) : C.offBlockProjection P (Ad X) = Ad (C.offBlockProjection P X) := by
    change C.offBlockProjection P (h.val * X * (h⁻¹).val) = h.val * C.offBlockProjection P X * (h⁻¹).val
    rw [C.offBlockProjection_mul_right P _ _ (C.block_frame_entries P _ hInv),
      C.offBlockProjection_mul_left P _ _ (C.block_frame_entries P _ hP)]
  let T (g : C.H) : A →ₗ[F] A := LinearMap.id -
    (LinearMap.mulLeftRight F ((g⁻¹).val, g.val)).comp (C.offBlockProjection P)
  have hComm (X : A) : T (C.matrixUnit y.val) (Ad X) = Ad (T (C.matrixUnit m.val) X) := by
    simp only [T, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hAd]
    congr 1
    rw [← hy, ← map_inv]
    simp only [LinearMap.mulLeftRight_apply, MulAut.conj_apply, Units.val_mul]
    change (h.val * ((C.matrixUnit m.val)⁻¹).val * (h⁻¹).val) *
      (h.val * C.offBlockProjection P X * (h⁻¹).val) * (h.val * (C.matrixUnit m.val).val * (h⁻¹).val) =
      h.val * (((C.matrixUnit m.val)⁻¹).val * C.offBlockProjection P X * (C.matrixUnit m.val).val) * (h⁻¹).val
    have hCancel (Z : A) : (h⁻¹).val * (h.val * Z) = Z := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    simp only [mul_assoc, hCancel]
  have hOp : T (C.matrixUnit y.val) =
      (Ad : A →ₗ[F] A) ∘ₗ T (C.matrixUnit m.val) ∘ₗ (Ad.symm : A →ₗ[F] A) := by
    apply LinearMap.ext
    intro X
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Ad.apply_symm_apply]
      using hComm (Ad.symm X)
  change Real.sqrt ((LocalFieldData.ofInstances F).normalizedAbs (LinearMap.det (T (C.matrixUnit y.val)))) =
    Real.sqrt ((LocalFieldData.ofInstances F).normalizedAbs (LinearMap.det (T (C.matrixUnit m.val))))
  rw [hOp, LinearMap.det_conj]

end Langlands.BaseChange.Unitary.SimilitudeModel
