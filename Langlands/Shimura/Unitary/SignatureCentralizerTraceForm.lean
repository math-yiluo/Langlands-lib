import Langlands.Shimura.Unitary.Signature
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Trace

/-! # The trace form of a semisimple signature centralizer -/

noncomputable section

open Algebra Matrix Polynomial
open scoped BigOperators Polynomial

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem signatureAdjoint_eq (r : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    signatureAdjoint n r X = signatureMatrix n r * Xᴴ * signatureMatrix n r := rfl

variable {r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} in
/-- A signature similitude with nonzero multiplier also satisfies `Aᴴ J A = c J`. -/
theorem conjTranspose_mul_signature_mul_of_similitude
    (hA : A * signatureAdjoint n r A = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c) (hc : c ≠ 0) :
    Aᴴ * signatureMatrix n r * A = (c : ℂ) • signatureMatrix n r := by
  rw [signatureAdjoint_eq] at hA
  set J := signatureMatrix n r
  have hJJ : J * J = 1 := signatureMatrix_sq n r
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have halg : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  have h1 : A * ((c : ℂ)⁻¹ • (J * Aᴴ * J)) = 1 := by
    rw [Matrix.mul_smul, hA, halg, smul_smul, inv_mul_cancel₀ hc', one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  have h3 : J * Aᴴ * J * A = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← h2, smul_smul, mul_inv_cancel₀ hc', one_smul]
  calc Aᴴ * J * A = J * ((J * Aᴴ * J) * A) := by
        simp only [← mul_assoc, hJJ, one_mul]
    _ = (c : ℂ) • J := by rw [h3, Matrix.mul_smul, mul_one]

/-- A semisimple complex matrix has an eigenbasis of the usual size. -/
theorem exists_eigenbasis_of_isSemisimple (g : M)
    (hg : Module.End.IsSemisimple g.toLin') :
    ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ),
      ∀ i, g.toLin' (b i) = d i • b i := by
  let S : Set (Fin n → ℂ) :=
    ⋃ z : ℂ, (Module.End.eigenspace g.toLin' z : Set (Fin n → ℂ))
  have hS : Submodule.span ℂ S = ⊤ := by
    change Submodule.span ℂ (⋃ z : ℂ, (Module.End.eigenspace g.toLin' z : Set (Fin n → ℂ))) = ⊤
    rw [← Submodule.iSup_eq_span]
    exact hg.iSup_eigenspace_eq_top
  obtain ⟨T, hTS, hspan, hli⟩ := exists_linearIndependent ℂ S
  letI : Finite T := hli.finite_of_isNoetherian
  letI : Fintype T := Fintype.ofFinite T
  let b₀ : Module.Basis T ℂ (Fin n → ℂ) := Module.Basis.mk hli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan, hS])
  have hn : Fintype.card T = Fintype.card (Fin n) :=
    (Module.finrank_eq_card_basis b₀).symm.trans (Module.finrank_fintype_fun_eq_card ℂ)
  let e := Fintype.equivOfCardEq hn
  let b := b₀.reindex e
  have hb (i : Fin n) : b i ∈ S := by
    change b₀.reindex e i ∈ S
    rw [Module.Basis.reindex_apply]
    change Module.Basis.mk hli _ (e.symm i) ∈ S
    rw [Module.Basis.mk_apply]
    exact hTS (e.symm i).property
  choose d hd using fun i : Fin n => Set.mem_iUnion.mp (hb i)
  exact ⟨b, d, fun i => Module.End.mem_eigenspace_iff.mp (hd i)⟩

/-- A finite family of semisimple complex matrices has a common
separable annihilating polynomial. -/
theorem exists_separable_aeval_of_semisimple_matrix_family {I : Type*} [Fintype I]
    (g : I → M) (hg : ∀ i, Module.End.IsSemisimple (g i).toLin') :
    ∃ p : ℂ[X], p.Separable ∧ aeval g p = 0 := by
  classical
  choose b d hb using fun i => exists_eigenbasis_of_isSemisimple (g i) (hg i)
  let S := Finset.univ.image (fun i : I × Fin n => d i.1 i.2)
  let p : ℂ[X] := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
  refine ⟨p, Polynomial.separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h), ?_⟩
  funext i
  have he : (aeval g p) i = aeval (g i) p :=
    (aeval_algHom_apply (Pi.evalAlgHom ℂ _ i) g p).symm
  rw [he]
  apply Matrix.toLinAlgEquiv'.injective
  change Matrix.toLinAlgEquiv' (aeval (g i) p) = Matrix.toLinAlgEquiv' (0 : M)
  rw [← aeval_algHom_apply, map_zero]
  change aeval (g i).toLin' p = 0
  apply (b i).ext
  intro j
  have hroot : p.eval (d i j) = 0 := by
    change (∏ z ∈ S, (Polynomial.X - Polynomial.C z)).eval (d i j) = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
      (by simp)
  rw [Module.End.aeval_apply_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (hb i j), (b i).ne_zero j⟩,
    hroot, zero_smul, LinearMap.zero_apply]

private theorem eq_zero_of_re_trace_mul_diagonalCommutant (d : Fin n → ℂ) (x : M)
    (hx : Commute x (Matrix.diagonal d))
    (h : ∀ y : M, Commute y (Matrix.diagonal d) → (Matrix.trace (x * y)).re = 0) : x = 0 := by
  ext i j
  change x i j = 0
  by_cases hd : d i = d j
  · let y : M := Matrix.single j i (star (x i j))
    have hy : Commute y (Matrix.diagonal d) := by
      show y * Matrix.diagonal d = Matrix.diagonal d * y
      ext k l
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hkl : j = k ∧ i = l
      · rcases hkl with ⟨rfl, rfl⟩
        rw [hd, mul_comm]
      · simp [y, Matrix.single_apply, hkl]
    specialize h y hy
    change (Matrix.trace (x * Matrix.single j i (star (x i j)))).re = 0 at h
    rw [Matrix.trace_mul_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
    change (x i j * star (x i j)).re = 0 at h
    have he : x i j * star (x i j) = Complex.ofReal (Complex.normSq (x i j)) :=
      Complex.mul_conj (x i j)
    rw [he, Complex.ofReal_re] at h
    exact Complex.normSq_eq_zero.mp h
  · have hh := congrArg (fun m : M => m i j) hx.eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d i), ← sub_eq_zero,
      ← mul_sub] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (Ne.symm hd))

/-- The real part of the multiplication trace is nondegenerate on the complex
commutant of a semisimple matrix. -/
theorem eq_zero_of_re_trace_mul_commutant (g : M) (hg : Module.End.IsSemisimple g.toLin')
    (x : M) (hx : Commute x g)
    (h : ∀ y : M, Commute y g → (Matrix.trace (x * y)).re = 0) : x = 0 := by
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple g hg
  let e : M ≃ₐ[ℂ] M := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have hg' : e g = Matrix.diagonal d := by
    ext i j
    change LinearMap.toMatrix b b g.toLin' i j = _
    rw [LinearMap.toMatrix_apply, hb, map_smul]
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply, Finsupp.single_apply]
    · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
  have ht (z : M) : Matrix.trace (e z) = Matrix.trace z := by
    change Matrix.trace (LinearMap.toMatrix b b z.toLin') = Matrix.trace z
    rw [← LinearMap.trace_eq_matrix_trace ℂ b]
    exact Matrix.trace_toLin_eq z (Pi.basisFun ℂ (Fin n))
  apply e.injective
  rw [map_zero]
  refine eq_zero_of_re_trace_mul_diagonalCommutant d (e x) (hg' ▸ hx.map e) ?_
  intro y hy
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [← hg'] at hy
  have hz : Commute z g := by
    show z * g = g * z
    apply e.injective
    simpa only [map_mul] using hy.eq
  rw [← map_mul, ht]
  exact h z hz

private theorem re_trace_signatureAdjoint (r : ℕ) (x : M) :
    (Matrix.trace (signatureAdjoint n r x)).re = (Matrix.trace x).re := by
  change (Matrix.trace (signatureMatrix n r * star x * signatureMatrix n r)).re = _
  rw [Matrix.trace_mul_comm, ← mul_assoc, signatureMatrix_sq, one_mul,
    Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rfl

private theorem signatureAdjoint_commute_of_similitude (r : ℕ) (g : Mˣ) (c : ℝˣ)
    (hg : (g : M) * signatureAdjoint n r g = algebraMap ℝ M (c : ℝ))
    {y : M} (hy : Commute y (g : M)) :
    Commute (signatureAdjoint n r y) (g : M) := by
  let s := signatureAdjoint n r
  let a := Units.map (algebraMap ℝ M).toMonoidHom c
  have hs : s (g : M) = (g⁻¹ : Mˣ).val * a.val := by
    change s (g : M) = (g⁻¹ : Mˣ).val * algebraMap ℝ M (c : ℝ)
    rw [← hg, ← mul_assoc, g.inv_mul, one_mul]
  have hc : Commute (s y) (s (g : M)) := by
    change s y * s (g : M) = s (g : M) * s y
    simpa only [s.apply_mul] using (congrArg s hy.eq).symm
  have ha : Commute (s y) (↑(a⁻¹) : M) :=
    (Algebra.commutes ((c⁻¹ : ℝˣ).val) (s y)).symm
  have he := hc.mul_right ha
  rw [hs, mul_assoc, a.mul_inv, mul_one, Commute.units_inv_right_iff] at he
  exact he

/-- For a semisimple signature similitude the real trace form is nondegenerate
on its skew-adjoint commutant. -/
theorem eq_zero_of_re_trace_mul_signatureCentralizer (r : ℕ) (g : Mˣ) (c : ℝˣ)
    (hs : Module.End.IsSemisimple (g : M).toLin')
    (hg : (g : M) * signatureAdjoint n r g = algebraMap ℝ M (c : ℝ))
    (x : M) (hx : signatureAdjoint n r x = -x) (hxc : Commute x (g : M))
    (h : ∀ y : M, signatureAdjoint n r y = -y → Commute y (g : M) →
      (Matrix.trace (x * y)).re = 0) : x = 0 := by
  let s := signatureAdjoint n r
  apply eq_zero_of_re_trace_mul_commutant (g : M) hs x hxc
  intro y hy
  have hyc := signatureAdjoint_commute_of_similitude r g c hg hy
  have hskew : s (y - s y) = -(y - s y) := by
    have hsub : s (y - s y) = s y - s (s y) := s.linear.map_sub y (s y)
    rw [hsub, s.apply_apply, neg_sub]
  have hz := h (y - s y) hskew (hy.sub_left hyc)
  have hflip : (Matrix.trace (x * s y)).re = -(Matrix.trace (x * y)).re := by
    rw [← re_trace_signatureAdjoint r (x * s y)]
    change (Matrix.trace (s (x * s y))).re = _
    rw [s.apply_mul, s.apply_apply, show s x = -x from hx, mul_neg,
      Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm]
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re, hflip] at hz
  linarith

end Langlands.Shimura
