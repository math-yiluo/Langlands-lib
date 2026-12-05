import Langlands.Shimura.Unitary.SignatureUnitaryClassCode

/-! # Orthonormal eigenbases of elliptic signature similitudes -/

noncomputable section

open Matrix Polynomial
open Langlands.Sesquilinear

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- A semisimple complex matrix is diagonalized by an invertible matrix. -/
theorem exists_unit_mul_eq_diagonal_of_isSemisimple (g : Mat)
    (hg : Module.End.IsSemisimple g.toLin') :
    ∃ (U : Matˣ) (d : Fin n → ℂ), g * U.val = U.val * Matrix.diagonal d := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple g hg
  let j := Pi.basisFun ℂ (Fin n)
  let V := j.toMatrix b
  let _ : Invertible V := j.invertibleToMatrix b
  refine ⟨unitOfInvertible V, d, ?_⟩
  ext i k
  rw [Matrix.mul_diagonal]
  have h := congrFun (hb k) i
  rw [show g.toLin' (b k) = g *ᵥ b k by rfl] at h
  change (g *ᵥ b k) i = d k * b k i at h
  simpa [V, j, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply,
    mul_comm (d k)] using h

/-- The diagonal entries of a diagonalization are the roots of the characteristic
polynomial, with multiplicity. -/
theorem charpoly_roots_eq_of_mul_eq_diagonal (g : Mat) (U : Matˣ) (d : Fin n → ℂ)
    (hU : g * U.val = U.val * Matrix.diagonal d) :
    g.charpoly.roots = Finset.univ.val.map d := by
  have hD : (U⁻¹ : Matˣ).val * g * U.val = Matrix.diagonal d := by
    rw [mul_assoc, hU, U.inv_mul_cancel_left]
  have hc : g.charpoly = (Matrix.diagonal d).charpoly := by
    rw [← hD]
    have := Matrix.charpoly_units_conj U⁻¹ g
    simp
  rw [hc, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (d i))]
  simp only [Polynomial.roots_X_sub_C]
  exact Multiset.bind_singleton _ _

variable (r : ℕ)

local notation "J" => signatureMatrix n r
local notation "s" => signatureAdjoint n r

/-- In an eigenbasis of an elliptic similitude, the signature form pairs only basis
vectors with the same eigenvalue. -/
theorem eq_of_frame_entry_ne_zero (g U : Mat) (c : ℝ) (hc : c ≠ 0) (d : Fin n → ℂ)
    (hg : g * s g = algebraMap ℝ Mat c)
    (hU : g * U = U * Matrix.diagonal d)
    (hd : ∀ i, Complex.normSq (d i) = c) (i j : Fin n)
    (hij : (Uᴴ * J * U) i j ≠ 0) : d i = d j := by
  have hform := conjTranspose_mul_signature_mul_of_similitude hg hc
  have hmul : (Matrix.diagonal d)ᴴ * (Uᴴ * J * U) * Matrix.diagonal d =
      (c : ℂ) • (Uᴴ * J * U) := by
    calc
      _ = (U * Matrix.diagonal d)ᴴ * J * (U * Matrix.diagonal d) := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = (g * U)ᴴ * J * (g * U) := by rw [hU]
      _ = Uᴴ * (gᴴ * J * g) * U := by simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = (c : ℂ) • (Uᴴ * J * U) := by
        rw [hform, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have he := congrArg (fun A : Mat => A i j) hmul
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply, Matrix.smul_apply, smul_eq_mul] at he
  have hstar : star (d i) * d j = (c : ℂ) := by
    apply mul_right_cancel₀ hij
    linear_combination he
  have hii : star (d i) * d i = (c : ℂ) := by
    rw [← hd i, Complex.normSq_eq_conj_mul_self]
    rfl
  have hne : star (d i) ≠ 0 := by
    intro h0
    apply hc
    have := hii
    rw [h0, zero_mul] at this
    exact_mod_cast this.symm
  exact (mul_left_cancel₀ hne (hii.trans hstar.symm))

/-- An elliptic semisimple similitude of the signature form, all of whose
eigenvalues `z` satisfy `|z|² = c`, has an eigenbasis that is orthonormal for the
form up to signs. -/
theorem exists_signature_orthonormal_eigenbasis (g : Mat) (c : ℝ) (hc : c ≠ 0)
    (hg : g * s g = algebraMap ℝ Mat c)
    (hss : Module.End.IsSemisimple g.toLin')
    (hell : ∀ z ∈ g.charpoly.roots, Complex.normSq z = c) :
    ∃ (U : Matˣ) (d : Fin n → ℂ) (b : Fin n → Bool),
      g * U.val = U.val * Matrix.diagonal d ∧ (∀ i, Complex.normSq (d i) = c) ∧
      U.valᴴ * J * U.val = Matrix.diagonal (fun i => if b i then 1 else -1) := by
  classical
  obtain ⟨U₀, d, hU₀⟩ := exists_unit_mul_eq_diagonal_of_isSemisimple g hss
  have hroots := charpoly_roots_eq_of_mul_eq_diagonal g U₀ d hU₀
  have hd : ∀ i, Complex.normSq (d i) = c := fun i =>
    hell (d i) (by rw [hroots]; exact Multiset.mem_map_of_mem d (Finset.mem_univ i))
  let α := Set.range d
  let _ : Fintype α := (Set.finite_range d).fintype
  let l : Fin n → α := fun i => ⟨d i, Set.mem_range_self i⟩
  let W := fun a : α => {i : Fin n // l i = a}
  let e : (Σ a, W a) ≃ Fin n := Equiv.sigmaFiberEquiv l
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let H₀ : Matˣ := star U₀ * signatureUnit n r * U₀
  have hH₀val : H₀.val = U₀.valᴴ * J * U₀.val := rfl
  let H : (Matrix (Σ a, W a) (Σ a, W a) ℂ)ˣ := Units.map E.toMonoidHom H₀
  have hHval : H.val = E (U₀.valᴴ * J * U₀.val) := rfl
  have hstar (A : Mat) : E Aᴴ = (E A)ᴴ := rfl
  have hherm : H.valᴴ = H.val := by
    rw [hHval, ← hstar]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    rw [show Jᴴ = J from signatureMatrix_star n r]
  have hsupp : ∀ a b, a ≠ (Equiv.refl α) b → sigmaMatrixBlock H.val a b = 0 := by
    intro a b hab
    ext i j
    change (U₀.valᴴ * J * U₀.val) i.val j.val = 0
    by_contra hij
    have h := eq_of_frame_entry_ne_zero r g U₀.val c hc d hg hU₀ hd i.val j.val hij
    apply hab
    have hi : l i.val = a := i.property
    have hj : l j.val = b := j.property
    rw [← hi, ← hj]
    exact Subtype.ext h
  obtain ⟨P, signs, hP, hfixed, hpaired⟩ := exists_pairedBlock_sign_normalForm
    (Equiv.refl α) (fun a => rfl) H H hherm hherm hsupp hsupp
  let V : Matˣ := Units.map E.symm.toMonoidHom P
  have hv : E V.val = P.val := E.apply_symm_apply P.val
  have hdE : E (Matrix.diagonal d) = Matrix.diagonal (fun a : Σ a, W a => a.1.val) := by
    change (Matrix.diagonal d).submatrix e e = _
    rw [Matrix.submatrix_diagonal_equiv]
    exact congrArg Matrix.diagonal (funext fun a => congrArg Subtype.val a.2.property)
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
  have hdiagP : P.valᴴ * H.val * P.val =
      Matrix.diagonal (fun x : Σ a, W a => if F x then 1 else -1) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst b
      have h1 := congrArg (fun A : Matrix (W a) (W a) ℂ => A i j) (hfixed a rfl)
      simp only [sigmaMatrixBlock_apply] at h1
      rw [h1]
      by_cases hij : i = j
      · subst j
        simp [F]
      · have hne : (⟨a, i⟩ : Σ a, W a) ≠ ⟨a, j⟩ := fun h => hij (eq_of_heq (Sigma.mk.inj h).2)
        rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hne]
    · have h1 := congrArg (fun A : Matrix (W a) (W b) ℂ => A i j) (hpaired a b (Or.inl hab))
      have h2 := congrArg (fun A : Matrix (W a) (W b) ℂ => A i j) (hsupp a b hab)
      simp only [sigmaMatrixBlock_apply, Matrix.zero_apply] at h1 h2
      have hne : (⟨a, i⟩ : Σ a, W a) ≠ ⟨b, j⟩ := fun h => hab (Sigma.mk.inj h).1
      rw [h1, h2]
      simp [hne]
  refine ⟨U₀ * V, d, fun i => F (e.symm i), ?_, hd, ?_⟩
  · change g * (U₀.val * V.val) = U₀.val * V.val * Matrix.diagonal d
    rw [← mul_assoc, hU₀, mul_assoc, ← hV, ← mul_assoc]
  · apply E.injective
    have hJ : E ((U₀.val * V.val)ᴴ * J * (U₀.val * V.val)) = P.valᴴ * H.val * P.val := by
      rw [Matrix.conjTranspose_mul, hHval]
      simp only [map_mul, hstar, hv, mul_assoc]
    change E ((U₀.val * V.val)ᴴ * J * (U₀.val * V.val)) = _
    rw [hJ, hdiagP]
    change _ = (Matrix.diagonal (fun i : Fin n => if F (e.symm i) then (1 : ℂ) else -1)).submatrix
      e e
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Conjugates of diagonal matrices by one invertible matrix multiply entrywise. -/
theorem conj_diagonal_mul_conj_diagonal (U : Matˣ) (v w : Fin n → ℂ) :
    (U.val * Matrix.diagonal v * U⁻¹.val) * (U.val * Matrix.diagonal w * U⁻¹.val) =
      U.val * Matrix.diagonal (v * w) * U⁻¹.val := by
  have h : U⁻¹.val * U.val = 1 := U.inv_mul
  calc (U.val * Matrix.diagonal v * U⁻¹.val) * (U.val * Matrix.diagonal w * U⁻¹.val)
      = U.val * (Matrix.diagonal v * (U⁻¹.val * U.val) * Matrix.diagonal w) * U⁻¹.val := by
        simp only [Matrix.mul_assoc]
    _ = U.val * Matrix.diagonal (v * w) * U⁻¹.val := by
        rw [h, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        rfl

/-- If `U` carries the signature form to a diagonal sign matrix, then the signature
adjoint of `U · diag(w) · U⁻¹` is `U · diag(w̄) · U⁻¹`. -/
theorem signatureAdjoint_conj_diagonal (U : Matˣ) (b : Fin n → Bool)
    (hU : U.valᴴ * J * U.val = Matrix.diagonal (fun i => if b i then 1 else -1))
    (w : Fin n → ℂ) :
    s (U.val * Matrix.diagonal w * U⁻¹.val) = U.val * Matrix.diagonal (star w) * U⁻¹.val := by
  have hSS : Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) *
      Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hSh : (Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1))ᴴ =
      Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : b i <;> simp [h]
  have hcomm : Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) * Matrix.diagonal (star w) =
      Matrix.diagonal (star w) * Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hJh : Jᴴ = J := by rw [← Matrix.star_eq_conjTranspose, signatureMatrix_star]
  have hinv : U⁻¹.val =
      Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) * U.valᴴ * J := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    calc Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) * U.valᴴ * J * U.val
        = Matrix.diagonal (fun i => if b i then (1 : ℂ) else -1) * (U.valᴴ * J * U.val) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, hSS]
  have hDh : (Matrix.diagonal w)ᴴ = Matrix.diagonal (star w) := Matrix.diagonal_conjTranspose w
  rw [signatureAdjoint_eq, hinv]
  simp only [Matrix.conjTranspose_mul, hJh, hSh, hDh, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J J, signatureMatrix_sq, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal fun i => if b i then (1 : ℂ) else -1)
      (Matrix.diagonal (star w)), hcomm, Matrix.mul_assoc]

end Langlands.Shimura
