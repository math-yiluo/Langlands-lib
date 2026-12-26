import Langlands.Endoscopy.GenericIntertwining.UnitaryTensorDiagonal

/-! # Weighted symmetric and alternating coordinates for tensor induction -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Parameter ClassicalReflection ArtinBlocks Matrix
open scoped Classical

namespace UnitaryBlocks.Tensor
variable {m n : ℕ}

/-- Order the coordinates by increasing height. On vectors vanishing at all
higher coordinates it suffices to compute one coordinate of the action. -/
theorem sorted {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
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

private def entries (m n : ℕ) : Mat (Fin m) (Fin n) ≃ₗ[ℂ] (Fin m × Fin n → ℂ) where
  toFun P a := P a.1 a.2
  invFun v := Matrix.of fun i j => v (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def changeTensor (C D : ComplexGL m) : Sq (Fin m) ≃ₗ[ℂ] Sq (Fin m) where
  toFun P := C.val * P * D.val.transpose
  invFun P := C.inv * P * D.inv.transpose
  left_inv P := by
    simp only [Matrix.mul_assoc,← transpose_mul,D.inv_val,transpose_one,Matrix.mul_one]
    rw [← Matrix.mul_assoc,C.inv_val,Matrix.one_mul]
  right_inv P := by
    simp only [Matrix.mul_assoc,← transpose_mul,D.val_inv,transpose_one,Matrix.mul_one]
    rw [← Matrix.mul_assoc,C.val_inv,Matrix.one_mul]
  map_add' P Q := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c P := by simp

private lemma relabel {ι κ : Type} (e : ι ≃ κ) {X : ComplexGL n} {d : κ → ℂ}
    (h : IndexedDiagonal X (fun j => d (e j))) : IndexedDiagonal X d := by
  obtain ⟨g,C,U,hC,hU,he⟩ := h
  exact ⟨g.trans e,C,U,hC,hU,he⟩

private lemma ordinary {A B X} (act : ∀ Z : Sq (Fin m),
    flatten m m ((A : ComplexGL m).val * Z * (B : ComplexGL m).val.transpose) =
      (X : ComplexGL (m*m)).val *ᵥ flatten m m Z)
    {ι κ : Type} (u : ι → ℂ) (v : κ → ℂ) (ha : IndexedDiagonal A u) (hb : IndexedDiagonal B v) :
    IndexedDiagonal X (fun p : ι × κ => u p.1 * v p.2) := by
  obtain ⟨f,C,U,hC,hU,hu⟩ := ha
  obtain ⟨g,D,V,hD,hV,hv⟩ := hb
  apply relabel (Equiv.prodCongr f g)
  refine sorted ((changeTensor C D).trans (flatten m m)) (entries m m)
    (fun a => (a.1.val : ℤ) + a.2.val) (fun P => U.val * P * V.val.transpose) ?_ ?_
  · intro P
    have hc : A.val * C.val = C.val * U.val :=
      congrArg Units.val (show A * C = C * U by rw [hC,inv_mul_cancel_right])
    have hd : B.val * D.val = D.val * V.val :=
      congrArg Units.val (show B * D = D * V by rw [hD,inv_mul_cancel_right])
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← act]
    apply congrArg (flatten m m)
    change C.val * (U.val * P * V.val.transpose) * D.val.transpose =
      A.val * (C.val * P * D.val.transpose) * B.val.transpose
    simp only [Matrix.mul_assoc,← transpose_mul,hd]
    rw [← Matrix.mul_assoc A.val,hc,Matrix.mul_assoc]
  · rintro P ⟨i,j⟩ hz
    change (U.val * P * V.val.transpose) i j = u (f i) * v (g j) * P i j
    rw [leading hU _ (fun k => (k.val : ℤ)) _ P i j,transpose_apply,hu,hv]
    · exact fun a b => hz (a,b)
    · intro a b hba hb
      have := (lt_or_gt_of_ne hba).resolve_left (fun h => hb (hV h))
      omega

variable {ι : Type} [LinearOrder ι] (f : Fin m ≃ ι) (t : ι → ℂˣ)

private def mix (P : Sq (Fin m)) (i j : Fin m) : ℂ :=
  (t (f j) : ℂ) * P i j + if f j < f i then -(t (f i) : ℂ) * P j i else (t (f i) : ℂ) * P j i

private lemma vanish (P : Sq (Fin m)) (i j : Fin m) (h : mix f t P i j = 0)
    (h' : mix f t P j i = 0) : P i j = 0 := by
  apply (mul_eq_zero.mp (show (t (f j) : ℂ) * P i j = 0 from ?_)).resolve_left (t _).ne_zero
  rcases lt_trichotomy (f i) (f j) with hl | he | hl
  · simp only [mix,hl,not_lt_of_ge hl.le,↓reduceIte] at h h'
    linear_combination (h - h') / 2
  · obtain rfl := f.injective he
    simp only [mix,lt_self_iff_false,↓reduceIte] at h
    linear_combination h / 2
  · simp only [mix,hl,not_lt_of_ge hl.le,↓reduceIte] at h h'
    linear_combination (h + h') / 2

private def mixMap : Module.End ℂ (Sq (Fin m)) where
  toFun P := Matrix.of (mix f t P)
  map_add' P Q := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply,mix]
    split <;> ring
  map_smul' c P := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul,mix]
    split <;> ring

private def mixedEntries : Sq (Fin m) ≃ₗ[ℂ] (Fin m × Fin m → ℂ) := by
  have hin : Function.Injective (mixMap f t) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P h
    have hz (i j : Fin m) : mix f t P i j = 0 := congrFun (congrFun h i) j
    ext i j
    exact vanish f t P i j (hz i j) (hz j i)
  exact (LinearEquiv.ofBijective (mixMap f t)
    ⟨hin, (LinearMap.injective_iff_surjective).mp hin⟩).trans (entries m m)

private lemma exchanged {A B : ComplexGL m} {X : ComplexGL (m*m)} (δ : ℂ)
    (act : ∀ Z : Sq (Fin m), flatten m m (A.val * (δ • Z.transpose) * B.val.transpose) =
      X.val *ᵥ flatten m m Z)
    (ha : IndexedDiagonal (A * B) (fun i => (t i : ℂ) ^ 2)) :
    IndexedDiagonal X (fun p : ι × ι =>
      (t p.1 : ℂ) * (t p.2 : ℂ) * (if p.2 < p.1 then -δ else δ)) := by
  obtain ⟨g,C,U,hC,hU,hu⟩ := ha
  let D := B * C
  apply relabel (Equiv.prodCongr g g)
  refine sorted ((changeTensor C D).trans (flatten m m)) (mixedEntries g t)
    (fun a => (a.1.val : ℤ) + a.2.val) (fun P => δ • (U.val * P.transpose)) ?_ ?_
  · intro P
    have hc : A.val * D.val = C.val * U.val :=
      congrArg Units.val (show A * D = C * U by rw [show D = B * C from rfl,← mul_assoc,hC,
        inv_mul_cancel_right])
    have hd : B.val * C.val = D.val := rfl
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,← act]
    apply congrArg (flatten m m)
    change C.val * (δ • (U.val * P.transpose)) * D.val.transpose =
      A.val * (δ • (C.val * P * D.val.transpose).transpose) * B.val.transpose
    rw [transpose_mul,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,← transpose_mul]
    rw [← Matrix.mul_assoc A.val,hc,Matrix.mul_assoc,← hd,Matrix.mul_assoc B.val]
  · rintro P ⟨i,j⟩ hz
    have vanish_ab (a b : Fin m) (h : (i.val : ℤ) + j.val < a.val + (b.val : ℤ)) : P a b = 0 :=
      vanish g t _ _ _ (hz (a,b) h) (hz (b,a) (by rw [add_comm (a.val : ℤ)] at h; exact h))
    have lead (a b : Fin m) (h : (i.val : ℤ) + j.val = a.val + (b.val : ℤ)) :
        (δ • (U.val * P.transpose)) a b = δ * ((t (g a) : ℂ) ^ 2 * P b a) := by
      rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_eq_single a]
      · rw [transpose_apply,hu]
      · intro k hka
        rw [transpose_apply]
        rcases lt_or_gt_of_ne hka with hlt | hgt
        · rw [hU hlt,zero_mul]
        · rw [vanish_ab b k (by omega),mul_zero]
    change mix g t (δ • (U.val * P.transpose)) i j =
      (t (g i) : ℂ) * (t (g j) : ℂ) * (if g j < g i then -δ else δ) * mix g t P i j
    simp only [mix,lead i j rfl,lead j i (add_comm _ _)]
    split <;> ring

end UnitaryBlocks.Tensor
open UnitaryBlocks.Tensor

theorem unitaryTensorDiagonal : UnitaryTensorDiagonalStatement := by
  intro m A B X
  exact ⟨fun h _ _ => ordinary h,fun δ h _ _ t => exchanged t δ h⟩

end Langlands.Endoscopy.GenericIntertwining
