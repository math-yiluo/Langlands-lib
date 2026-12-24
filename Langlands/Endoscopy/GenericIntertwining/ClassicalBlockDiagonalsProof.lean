import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals

/-! # Computing the labelled diagonals of classical parameter blocks -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open Parameter ClassicalReflection Matrix
open scoped Classical

universe u
namespace ArtinBlocks

variable {m n : ℕ}

/-- Order the coordinates by increasing height. On vectors vanishing at all
higher coordinates it suffices to compute one coordinate of the action. -/
private theorem sorted {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {A : ComplexGL n} {d : ι → ℂ} (e : V ≃ₗ[ℂ] (Fin n → ℂ)) (r : V ≃ₗ[ℂ] (ι → ℂ))
    (h : ι → ℤ) (S : V → V) (act : ∀ z, e (S z) = A.val *ᵥ e z)
    (step : ∀ z i, (∀ j, h i < h j → r z j = 0) → r (S z) i = d i * r z i) :
    IndexedDiagonal A d := by
  have hc : Fintype.card ι = n := by
    simpa using (r.symm.trans e).finrank_eq
  let b := (Fintype.equivFinOfCardEq hc).symm
  let f := (Tuple.sort (h ∘ b)).trans b
  let a := r.trans (LinearEquiv.funCongrLeft ℂ ℂ f)
  let C := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (a.symm.trans e))
  let U := C⁻¹ * A * C
  have hC (z : V) : C.val *ᵥ a z = e z := by
    change (GeneralLinearGroup.toLin C).val (a z) = e z
    dsimp only [C]
    rw [MulEquiv.apply_symm_apply]
    change e (a.symm (a z)) = e z
    rw [LinearEquiv.symm_apply_apply]
  have hU (z : V) : U.val *ᵥ a z = a (S z) := by
    apply (GeneralLinearGroup.toLin C).toLinearEquiv.injective
    change C.val *ᵥ (U.val *ᵥ a z) = C.val *ᵥ a (S z)
    rw [hC, act, ← hC z, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    simp [U, ← mul_assoc]
  have entry (i j : Fin n) (hji : j ≤ i) :
      U.val i j = d (f i) * (Pi.single j 1 : Fin n → ℂ) i := by
    let z := a.symm (Pi.single j 1)
    have hz : a z = Pi.single j 1 := a.apply_symm_apply _
    have hz' (k) : r z (f k) = (Pi.single j 1 : Fin n → ℂ) k := congrFun hz k
    have hv := hU z
    rw [hz, mulVec_single_one] at hv
    change U.val i j = d (f i) * (Pi.single j 1 : Fin n → ℂ) i
    rw [← hz', show U.val i j = r (S z) (f i) from congrFun hv i]
    apply step
    intro l hl
    obtain ⟨k,rfl⟩ := f.surjective l
    have hle : h (f j) ≤ h (f i) := Tuple.monotone_sort (h ∘ b) hji
    have hne : k ≠ j := by rintro rfl; exact hl.not_ge hle
    rw [hz', Pi.single_eq_of_ne hne]
  refine ⟨f, C, U, by simp [U, ← mul_assoc], ?_, ?_⟩
  · intro i j hji
    change j < i at hji
    rw [entry i j (le_of_lt hji), Pi.single_eq_of_ne (ne_of_gt hji), mul_zero]
  · intro i
    rw [entry i i le_rfl, Pi.single_eq_same, mul_one]

private theorem inv_upper {U : ComplexGL m} (h : U.val.IsUpperTriangular) :
    (U⁻¹).val.IsUpperTriangular := by
  let := U.invertible
  simpa only [GeneralLinearGroup.coe_inv] using blockTriangular_inv_of_blockTriangular h

private theorem inv_diag {U : ComplexGL m} (h : U.val.IsUpperTriangular) (i : Fin m) :
    (U⁻¹).val i i = (U.val i i)⁻¹ := by
  have he := congrArg (fun A : Sq (Fin m) => A i i) U.mul_inv
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_eq_single i] at he
  · exact (inv_eq_of_mul_eq_one_right he).symm
  · intro j hji
    rcases lt_or_gt_of_ne hji with lt | gt
    · rw [h lt, zero_mul]
    · rw [inv_upper h gt, mul_zero]

variable {W : Type u} [Group W] [TopologicalSpace W]
  (x : LSource .nonarchimedean W) (X : LRep .nonarchimedean W m) (C U : ComplexGL m)
  (hX : X.val x = C * U * C⁻¹) (hU : U.val.IsUpperTriangular)

include hX hU in
private theorem opposite (Z : LRep .nonarchimedean W m) (hZ : lClassOf Z = lClassOf (dualL X)) :
    IndexedDiagonal (Z.val x) (fun i : Fin m => (U.val i i)⁻¹) := by
  obtain ⟨g, hg⟩ : ∃ g : ComplexGL m, ∀ t, g * (dualL X).val t = Z.val t * g :=
    Quotient.exact hZ.symm
  let t := GeneralLinear.inverseTranspose m ℂ
  let D := g * t C
  have hD : D * t U = Z.val x * D := by
    have he : g * t (X.val x) = Z.val x * g := hg x
    rw [hX, map_mul, map_mul, map_inv] at he
    dsimp only [D]
    rw [← mul_assoc (Z.val x), ← he]
    simp [mul_assoc]
  refine sorted (GeneralLinearGroup.toLin D).toLinearEquiv (LinearEquiv.refl ℂ _)
    (fun i => -(i.val : ℤ)) (fun z => (t U).val *ᵥ z) ?_ ?_
  · intro z
    change D.val *ᵥ ((t U).val *ᵥ z) = (Z.val x).val *ᵥ (D.val *ᵥ z)
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, hD]
  · intro z i hz
    change ((U⁻¹).valᵀ *ᵥ z) i = (U.val i i)⁻¹ * z i
    rw [mulVec, dotProduct, Fintype.sum_eq_single i]
    · rw [transpose_apply, inv_diag hU]
    · intro j hji
      rcases lt_or_gt_of_ne hji with lt | gt
      · have hj : z j = 0 := hz j (by omega)
        rw [hj, mul_zero]
      · rw [transpose_apply, inv_upper hU gt, zero_mul]

/-- Use either the increasing or decreasing order on the column indices. -/
private theorem leading {U : ComplexGL m} (hu : U.val.IsUpperTriangular)
    (R : Sq (Fin n)) (g : Fin n → ℤ) (hr : ∀ j k, k ≠ j → R k j ≠ 0 → g j < g k)
    (P : Mat (Fin m) (Fin n)) (i : Fin m) (j : Fin n)
    (hz : ∀ a b, (i.val : ℤ) + g j < a.val + g b → P a b = 0) :
    (U.val * P * R) i j = U.val i i * R j j * P i j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single j, Matrix.mul_apply, Fintype.sum_eq_single i]
  · ring
  · intro a h
    rcases lt_or_gt_of_ne h with h | h
    · rw [hu h, zero_mul]
    · rw [hz a j (by omega), mul_zero]
  · intro k h
    by_cases he : R k j = 0
    · rw [he, mul_zero]
    have hlt := hr j k h he
    suffices (U.val * P) i k = 0 by rw [this, zero_mul]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a < i
    · rw [hu ha, zero_mul]
    · rw [hz a k (by omega), mul_zero]

private def rectChange (C : ComplexGL m) (D : ComplexGL n) :
    Mat (Fin m) (Fin n) ≃ₗ[ℂ] Mat (Fin m) (Fin n) where
  toFun P := C.val * P * D.inv
  invFun P := C.inv * P * D.val
  left_inv P := by
    simp only [Matrix.mul_assoc, D.inv_val, Matrix.mul_one]
    rw [← Matrix.mul_assoc, C.inv_val, Matrix.one_mul]
  right_inv P := by
    simp only [Matrix.mul_assoc, D.val_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, C.val_inv, Matrix.one_mul]
  map_add' P Q := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c P := by simp

private def entries (m n : ℕ) : Mat (Fin m) (Fin n) ≃ₗ[ℂ] (Fin m × Fin n → ℂ) where
  toFun P a := P a.1 a.2
  invFun v := Matrix.of fun i j => v (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hX hU in
private theorem rectangle (Y : LRep .nonarchimedean W n) (D V : ComplexGL n)
    (hY : Y.val x = D * V * D⁻¹) (hV : V.val.IsUpperTriangular) :
    IndexedDiagonal ((mixedL X Y).val x)
        (fun a : Fin m × Fin n => U.val a.1 a.1 * (V.val a.2 a.2)⁻¹) := by
  refine sorted ((rectChange C D).trans (flatten m n)) (entries m n)
    (fun a => (a.1.val : ℤ) + -(a.2.val : ℤ)) (fun P => U.val * P * V.inv) ?_ ?_
  · intro P
    have hc : (X.val x).val * C.val = C.val * U.val :=
      congrArg Units.val (show X.val x * C = C * U by rw [hX, inv_mul_cancel_right])
    have hd : D.inv * (Y.val x).inv = V.inv * D.inv := by
      have hy := congrArg Inv.inv (show Y.val x * D = D * V by rw [hY, inv_mul_cancel_right])
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev] at hy
      exact congrArg Units.val hy
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← flatten_mixed]
    apply congrArg (flatten m n)
    change C.val * (U.val * P * V.inv) * D.inv =
      (X.val x).val * (C.val * P * D.inv) * (Y.val x).inv
    simp only [Matrix.mul_assoc, hd]
    rw [← Matrix.mul_assoc (X.val x).val C.val, hc, Matrix.mul_assoc]
  · rintro P ⟨i,j⟩ hz
    change (U.val * P * (V⁻¹).val) i j = U.val i i * (V.val j j)⁻¹ * P i j
    rw [leading hU _ (fun k => -(k.val : ℤ)) _ P i j, inv_diag hV]
    · exact fun a b => hz (a,b)
    · intro a b hba hb
      have := (lt_or_gt_of_ne hba).resolve_right (fun h => hb (inv_upper hV h))
      omega

private theorem square_vanish {δ : ℂ} (Z : square (Fin m) δ) (c : ℤ)
    (h : ∀ p : SquareIndex m δ, c < p.val.1.val + (p.val.2.val : ℤ) →
      Z.val p.val.1 p.val.2 = 0)
    (i j : Fin m) (hij : c < i.val + (j.val : ℤ)) : Z.val i j = 0 := by
  have hz (a b : Fin m) : Z.val b a = δ * Z.val a b := by
    have e : Z.valᵀ = δ • Z.val := Z.property
    exact congrArg (fun M => M a b) e
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact h ⟨(i,j),Or.inl lt⟩ hij
  · by_cases he : δ = 1
    · exact h ⟨(i,i),Or.inr ⟨rfl,he⟩⟩ hij
    have : (δ - 1) * Z.val i i = 0 := by rw [sub_mul, one_mul, ← hz, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr he)
  · have e : Z.val j i = 0 := h ⟨(j,i),Or.inl gt⟩ (by change c < j.val + (i.val : ℤ); omega)
    rw [hz, e, mul_zero]

/-- Restrict to independent entries, using half the diagonal when extending
an upper triangular matrix by the signed transpose. -/
private def independent (m : ℕ) (δ : ℂ) (hδ : δ * δ = 1) :
    square (Fin m) δ ≃ₗ[ℂ] (SquareIndex m δ → ℂ) := by
  let r : square (Fin m) δ →ₗ[ℂ] (SquareIndex m δ → ℂ) :=
    { toFun := fun Z a => Z.val a.val.1 a.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine LinearEquiv.ofBijective r ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro Z h
    apply Subtype.ext
    ext i j
    exact square_vanish Z (-1) (fun p _ => congrFun h p) i j (by omega)
  · intro v
    let P : Sq (Fin m) := Matrix.of fun i j =>
      if h : i < j ∨ (i = j ∧ δ = 1) then
        if i = j then v ⟨(i,j),h⟩ / 2 else v ⟨(i,j),h⟩
      else 0
    refine ⟨⟨P + δ • Pᵀ, ?_⟩, ?_⟩
    · change (P + δ • Pᵀ)ᵀ = δ • (P + δ • Pᵀ)
      simp [smul_add, smul_smul, hδ, add_comm]
    · funext ⟨⟨i,j⟩, h⟩
      change i < j ∨ (i = j ∧ δ = 1) at h
      change P i j + δ * P j i = v ⟨(i,j),h⟩
      rcases h with lt | ⟨rfl,rfl⟩
      · simp [P, lt, lt.ne, lt.ne', lt.not_gt]
      · simp [P]

private def squareChange (C : ComplexGL m) (δ : ℂ) :
    square (Fin m) δ ≃ₗ[ℂ] square (Fin m) δ where
  toFun := congrSquare C.val
  invFun := congrSquare C.inv
  left_inv Z := by
    apply Subtype.ext
    change C.inv * (C.val * Z.val * C.valᵀ) * C.invᵀ = Z.val
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, C.inv_val, transpose_one,
      Matrix.mul_one, ← Matrix.mul_assoc, C.inv_val, Matrix.one_mul]
  right_inv Z := by
    apply Subtype.ext
    change C.val * (C.inv * Z.val * C.invᵀ) * C.valᵀ = Z.val
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, C.val_inv, transpose_one,
      Matrix.mul_one, ← Matrix.mul_assoc, C.val_inv, Matrix.one_mul]
  map_add' Z Z' := by
    apply Subtype.ext
    simp [congrSquare, Matrix.mul_add, Matrix.add_mul]
  map_smul' c Z := by
    apply Subtype.ext
    simp [congrSquare]

include hX hU in
private theorem signed (δ : ℂ) (hδ : δ * δ = 1) :
    IndexedDiagonal ((squareL δ X).val x)
      (fun a : SquareIndex m δ => U.val a.val.1 a.val.1 * U.val a.val.2 a.val.2) := by
  refine sorted ((squareChange C δ).trans (squareCoords m δ)) (independent m δ hδ)
    (fun a => a.val.1.val + (a.val.2.val : ℤ)) (congrSquare U.val) ?_ ?_
  · intro Z
    have hc : (X.val x).val * C.val = C.val * U.val :=
      congrArg Units.val (show X.val x * C = C * U by rw [hX, inv_mul_cancel_right])
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← squareL_act]
    apply congrArg (squareCoords m δ)
    apply Subtype.ext
    change C.val * (U.val * Z.val * U.valᵀ) * C.valᵀ =
      (X.val x).val * (C.val * Z.val * C.valᵀ) * (X.val x).valᵀ
    simp only [Matrix.mul_assoc, ← transpose_mul, hc]
    rw [← Matrix.mul_assoc (X.val x).val C.val, hc, Matrix.mul_assoc]
  · rintro Z ⟨⟨i,j⟩,h⟩ hz
    change (U.val * Z.val * U.valᵀ) i j = U.val i i * U.val j j * Z.val i j
    rw [leading hU _ (fun k => (k.val : ℤ)) _ Z.val i j, transpose_apply]
    · exact square_vanish Z _ hz
    · intro a b hba hb
      have := (lt_or_gt_of_ne hba).resolve_left (fun h => hb (hU h))
      omega

end ArtinBlocks

open ArtinBlocks

theorem classicalBlockDiagonals : ClassicalBlockDiagonalsStatement.{u} := by
  intro W _ _ m x X C U hX hU
  exact ⟨opposite x X C U hX hU, fun Y => rectangle x X C U hX hU Y,
    signed x X C U hX hU⟩

end Langlands.Endoscopy.GenericIntertwining
