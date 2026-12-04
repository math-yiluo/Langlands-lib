import Langlands.LinearAlgebra.HermitianPairedBlockNormalForm
import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Finite conjugacy data for a semisimple signature similitude -/

noncomputable section

open Algebra Matrix
open Langlands.Sesquilinear

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem exists_diagonalizing_unit (g : Mˣ)
    (hg : Module.End.IsSemisimple g.val.toLin') :
    ∃ (U : Mˣ) (d : Fin n → ℂ), (∀ i, d i ≠ 0) ∧
      g.val * U.val = U.val * Matrix.diagonal d := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple g.val hg
  let j := Pi.basisFun ℂ (Fin n)
  let V := j.toMatrix b
  letI : Invertible V := j.invertibleToMatrix b
  let U : Mˣ := unitOfInvertible V
  have hU : g.val * U.val = U.val * Matrix.diagonal d := by
    ext i k
    rw [Matrix.mul_diagonal]
    have h := congrFun (hb k) i
    rw [show g.val.toLin' (b k) = g.val *ᵥ b k by rfl] at h
    change (g.val *ᵥ b k) i = d k * b k i at h
    simpa [U, V, j, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply,
      mul_comm (d k)] using h
  have hD : ((U⁻¹ * g * U : Mˣ) : M) = Matrix.diagonal d := by
    change (U⁻¹ : Mˣ).val * g.val * U.val = _
    rw [mul_assoc, hU, U.inv_mul_cancel_left]
  have hdet := Matrix.isUnits_det_units (U⁻¹ * g * U)
  rw [hD, Matrix.det_diagonal] at hdet
  exact ⟨U, d, fun i => Finset.prod_ne_zero_iff.mp hdet.ne_zero i (Finset.mem_univ _), hU⟩

variable (r : ℕ)
local notation "J" => signatureMatrix n r
local notation "s" => signatureAdjoint n r

private theorem conjTranspose_mul_signature_mul (u : Mˣ) (c : ℝ)
    (hu : u.val * s u.val = algebraMap ℝ M c) :
    u.valᴴ * J * u.val = c • J := by
  have hs : s u.val = (u⁻¹ : Mˣ).val * algebraMap ℝ M c := by
    rw [← hu, u.inv_mul_cancel_left]
  have he : s u.val * u.val = algebraMap ℝ M c := by
    rw [hs, mul_assoc, Algebra.commutes c u.val, u.inv_mul_cancel_left]
  change (J * u.valᴴ * J) * u.val = algebraMap ℝ M c at he
  calc
    u.valᴴ * J * u.val = J * ((J * u.valᴴ * J) * u.val) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, signatureMatrix_sq, one_mul]
    _ = c • J := by rw [he, ← Algebra.commutes c J, ← Algebra.smul_def]

private def frameGram (U : Mˣ) : Mˣ := star U * signatureUnit n r * U

@[simp] private theorem frameGram_val (U : Mˣ) :
    (frameGram r U).val = U.valᴴ * J * U.val := rfl

private theorem frameGram_hermitian (U : Mˣ) :
    (frameGram r U).valᴴ = (frameGram r U).val := by
  have hJ : Jᴴ = J := signatureMatrix_star n r
  simp only [frameGram_val, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hJ, mul_assoc]

private theorem frameGram_entry_mul (u U : Mˣ) (c : ℝ) (d : Fin n → ℂ)
    (hu : u.val * s u.val = algebraMap ℝ M c)
    (hU : u.val * U.val = U.val * Matrix.diagonal d) (i j : Fin n)
    (hij : (frameGram r U).val i j ≠ 0) : star (d i) * d j = (c : ℂ) := by
  have hmul :
      (Matrix.diagonal d)ᴴ * (frameGram r U).val * Matrix.diagonal d =
        c • (frameGram r U).val := by
    calc
      _ = (U.val * Matrix.diagonal d)ᴴ * J * (U.val * Matrix.diagonal d) := by
        simp only [frameGram_val, Matrix.conjTranspose_mul, mul_assoc]
      _ = (u.val * U.val)ᴴ * J * (u.val * U.val) := by rw [hU]
      _ = U.valᴴ * (u.valᴴ * J * u.val) * U.val := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = c • (frameGram r U).val := by
        rw [conjTranspose_mul_signature_mul r u c hu, mul_smul_comm, smul_mul_assoc, frameGram_val]
  have he := congrArg (fun A : M => A i j) hmul
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply, Matrix.smul_apply, Complex.real_smul] at he
  apply mul_right_cancel₀ hij
  exact (by linear_combination he)

private theorem exists_nonzero_column_entry (A : Mˣ) (j : Fin n) :
    ∃ i, A.val i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun m : M => m j j) A.inv_mul
  simp only [Matrix.mul_apply, h, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq] at he
  exact zero_ne_one he

private theorem is_signatureUnitary_of_same_frameGram (U V : Mˣ)
    (h : (frameGram r U).val = (frameGram r V).val) :
    V * U⁻¹ ∈ signatureUnitary n r := by
  let k := V * U⁻¹
  have hk : k.val * U.val = V.val := congrArg Units.val (inv_mul_cancel_right V U)
  have hJ : k.valᴴ * J * k.val = J := by
    apply (Units.mulRight U).injective
    apply (Units.mulLeft (star U)).injective
    change U.valᴴ * (k.valᴴ * J * k.val * U.val) = U.valᴴ * (J * U.val)
    calc
      _ = (k.val * U.val)ᴴ * J * (k.val * U.val) := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = U.valᴴ * (J * U.val) := by rw [hk, ← frameGram_val, ← h, frameGram_val, mul_assoc]
  have hs : s k.val * k.val = 1 := by
    change (J * k.valᴴ * J) * k.val = 1
    rw [mul_assoc, mul_assoc, ← mul_assoc k.valᴴ, hJ, signatureMatrix_sq]
  apply ((signatureAdjoint n r).mem_unitary_iff k).mpr
  rw [show s k.val = (k⁻¹ : Mˣ).val by
    rw [← one_mul (k⁻¹ : Mˣ).val, ← hs, k.mul_inv_cancel_right]]
  exact k.mul_inv

/-- In a fixed complex semisimple conjugacy class with fixed real
similitude multiplier, equality of a finite sign code implies conjugacy
by the signature unitary group. -/
theorem exists_signatureUnitary_classCode (g : Mˣ) (c : ℝˣ)
    (hg : g.val * s g.val = algebraMap ℝ M (c : ℝ))
    (hs : Module.End.IsSemisimple g.val.toLin') :
    let X := {x : Mˣ // x.val * s x.val = algebraMap ℝ M (c : ℝ) ∧ IsConj g x}
    ∃ b : X → (Fin n → Bool), ∀ x y, b x = b y →
      ∃ k : signatureUnitary n r, SemiconjBy k.val.val x.val.val y.val.val := by
  classical
  intro X
  obtain ⟨U₀, d, hd, hU₀⟩ := exists_diagonalizing_unit g hs
  let α := Set.range d
  letI : Fintype α := (Set.finite_range d).fintype
  let l : Fin n → α := fun i => ⟨d i, Set.mem_range_self i⟩
  let W := fun a : α => {i : Fin n // l i = a}
  let e : (Σ a, W a) ≃ Fin n := Equiv.sigmaFiberEquiv l
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let H : Mˣ → (Matrix (Σ a, W a) (Σ a, W a) ℂ)ˣ :=
    fun U => Units.map E.toMonoidHom (frameGram r U)
  let c₀ : ℂ := (c : ℝ)
  have hc : c₀ ≠ 0 := Complex.ofReal_ne_zero.mpr c.ne_zero
  have hcstar : star c₀ = c₀ := Complex.conj_ofReal _
  have hstarReal : ∀ t : ℝ, star (t : ℂ) = t := fun t => Complex.conj_ofReal t
  have hα (a : α) : a.val ≠ 0 := by
    rcases a with ⟨_, j, rfl⟩
    exact hd j
  have hpval (a : α) : c₀ / star a.val ∈ Set.range d := by
    obtain ⟨j, hj⟩ := a.property
    obtain ⟨i, hi⟩ := exists_nonzero_column_entry (frameGram r U₀) j
    have h := frameGram_entry_mul r g U₀ (c : ℝ) d hg hU₀ i j hi
    have h' := congrArg (starRingEnd ℂ) h
    refine ⟨i, (eq_div_iff (star_ne_zero.mpr (hα a))).mpr ?_⟩
    simp only [map_mul, starRingEnd_apply, star_star, hstarReal] at h'
    rw [← hj]
    exact h'
  let p₀ : α → α := fun a => ⟨c₀ / star a.val, hpval a⟩
  have hp₀ : Function.Involutive p₀ := by
    intro a
    apply Subtype.ext
    change c₀ / starRingEnd ℂ (c₀ / star a.val) = a.val
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, star_star, hcstar]
    change c₀ / (c₀ / a.val) = a.val
    field_simp [hc, hα a]
  let p : α ≃ α := Function.Involutive.toPerm p₀ hp₀
  have hstar (A : M) : E Aᴴ = (E A)ᴴ := rfl
  have hsupp (u U : Mˣ) (hu : u.val * s u.val = algebraMap ℝ M (c : ℝ))
      (hU : u.val * U.val = U.val * Matrix.diagonal d) :
      ∀ a b, a ≠ p b → sigmaMatrixBlock (H U).val a b = 0 := by
    intro a b hab
    ext i j
    change (frameGram r U).val i.val j.val = 0
    by_contra hij
    have h := frameGram_entry_mul r u U (c : ℝ) d hu hU i.val j.val hij
    have hi : d i.val = a.val := congrArg Subtype.val i.property
    have hj : d j.val = b.val := congrArg Subtype.val j.property
    rw [hi, hj] at h
    apply hab
    apply Subtype.ext
    change a.val = c₀ / star b.val
    apply (eq_div_iff (star_ne_zero.mpr (hα b))).mpr
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [map_mul, starRingEnd_apply, star_star, hstarReal] at h2
    exact h2
  have hH (U : Mˣ) : (H U).valᴴ = (H U).val := by
    change (E (frameGram r U).val)ᴴ = E (frameGram r U).val
    rw [← hstar, frameGram_hermitian]
  have hdE : E (Matrix.diagonal d) = Matrix.diagonal (fun a : Σ a, W a => a.1.val) := by
    change (Matrix.diagonal d).submatrix e e = _
    rw [Matrix.submatrix_diagonal_equiv]
    exact congrArg Matrix.diagonal (funext fun a => congrArg Subtype.val a.2.property)
  let Normalized : (Fin n → Bool) → Matrix (Σ a, W a) (Σ a, W a) ℂ → Prop := fun b A =>
    (∀ a, p a = a → sigmaMatrixBlock A a a =
      Matrix.diagonal (fun i => if b (e ⟨a, i⟩) then 1 else -1)) ∧
    ∀ a b, a ≠ b ∨ p a ≠ a → sigmaMatrixBlock A a b = sigmaMatrixBlock (H U₀).val a b
  have hnormal (x : X) :
      ∃ (U : Mˣ) (b : Fin n → Bool),
        x.val.val * U.val = U.val * Matrix.diagonal d ∧ Normalized b (H U).val := by
    obtain ⟨k, hk⟩ := isConj_iff.mp x.property.2
    have hk' : k.val * g.val = x.val.val * k.val := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hk)
    let U : Mˣ := k * U₀
    have hU : x.val.val * U.val = U.val * Matrix.diagonal d := by
      change x.val.val * (k.val * U₀.val) = k.val * U₀.val * Matrix.diagonal d
      rw [← mul_assoc, ← hk', mul_assoc, hU₀, ← mul_assoc]
    obtain ⟨P, signs, hP, hfixed, hpaired⟩ := exists_pairedBlock_sign_normalForm p hp₀
      (H U) (H U₀) (hH U) (hH U₀) (hsupp x.val U x.property.1 hU) (hsupp g U₀ hg hU₀)
    let V : Mˣ := Units.map E.symm.toMonoidHom P
    have hv : E V.val = P.val := E.apply_symm_apply P.val
    have hV : V.val * Matrix.diagonal d = Matrix.diagonal d * V.val := by
      apply E.injective
      rw [map_mul, map_mul, hv, hdE]
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hab : a = b
      · subst b
        exact mul_comm _ _
      · have hz := congrArg (fun A : Matrix (W a) (W b) ℂ => A i j) (hP a b hab)
        simp only [sigmaMatrixBlock_apply, Matrix.zero_apply] at hz
        simp only [hz, zero_mul, mul_zero]
    let F : (Σ a, W a) → Bool := fun x => signs x.1 x.2
    let b : Fin n → Bool := fun i => F (e.symm i)
    refine ⟨U * V, b, ?_, ?_⟩
    · change x.val.val * (U.val * V.val) = U.val * V.val * Matrix.diagonal d
      rw [← mul_assoc, hU, mul_assoc, ← hV, ← mul_assoc]
    · have hJ : (H (U * V)).val = P.valᴴ * (H U).val * P.val := by
        change E ((U.val * V.val)ᴴ * signatureMatrix n r * (U.val * V.val)) =
          P.valᴴ * E (U.valᴴ * signatureMatrix n r * U.val) * P.val
        rw [Matrix.conjTranspose_mul]
        simp only [map_mul, hstar, hv, mul_assoc]
      rw [hJ]
      refine ⟨fun a ha => ?_, hpaired⟩
      have hb : ∀ i : W a, b (e ⟨a, i⟩) = signs a i := fun i => by
        show F (e.symm (e ⟨a, i⟩)) = signs a i
        rw [e.symm_apply_apply]
      rw [hfixed a ha]
      simp only [hb]
  choose U b hU hN using hnormal
  refine ⟨b, fun x y hxy => ?_⟩
  have hgram : (H (U x)).val = (H (U y)).val := by
    ext ⟨a, i⟩ ⟨c, j⟩
    by_cases hc : a ≠ c ∨ p a ≠ a
    · exact congrArg (fun A : Matrix (W a) (W c) ℂ => A i j)
        (((hN x).2 a c hc).trans ((hN y).2 a c hc).symm)
    · push Not at hc
      obtain ⟨rfl, hp⟩ := hc
      exact congrArg (fun A : Matrix (W a) (W a) ℂ => A i j)
        (((hN x).1 a hp).trans (hxy ▸ ((hN y).1 a hp).symm))
  have hsame : (frameGram r (U x)).val = (frameGram r (U y)).val := E.injective hgram
  let k := U y * (U x)⁻¹
  have hk : k.val * (U x).val = (U y).val :=
    congrArg Units.val (inv_mul_cancel_right (U y) (U x))
  refine ⟨⟨k, is_signatureUnitary_of_same_frameGram r (U x) (U y) hsame⟩, ?_⟩
  show k.val * x.val.val = y.val.val * k.val
  apply (Units.mulRight (U x)).injective
  change k.val * x.val.val * (U x).val = y.val.val * k.val * (U x).val
  rw [mul_assoc, hU x, ← mul_assoc, hk, ← hU y, mul_assoc, hk]

end Langlands.Shimura
