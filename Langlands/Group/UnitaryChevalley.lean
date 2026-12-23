import Langlands.Group.CompactMatrixZariskiClosure
import Langlands.Endoscopy.Data.OutUnitaryForm

/-! # Compact groups of unitary matrices are cut out by complex polynomials -/

noncomputable section

set_option autoImplicit false

open Matrix MvPolynomial Langlands.GroupScheme.GeneralLinear
open Langlands.Endoscopy.Data.OutKernel

namespace Langlands.Group.UnitaryChevalley

variable {n : ℕ}

/-- The real form `[[Re M, -Im M], [Im M, Re M]]` of a complex matrix. -/
def realify (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

theorem realify_one : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have h0 : (1 : Matrix (Fin n) (Fin n) ℂ).map Complex.im = 0 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [realify, Matrix.map_one Complex.re Complex.zero_re Complex.one_re, h0, neg_zero,
    fromBlocks_one]

theorem realify_mul (M N : Matrix (Fin n) (Fin n) ℂ) :
    realify (M * N) = realify M * realify N := by
  simp only [realify, fromBlocks_multiply]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

/-- Realification as a monoid homomorphism. -/
def realifyHom : Matrix (Fin n) (Fin n) ℂ →* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ where
  toFun := realify
  map_one' := realify_one
  map_mul' := realify_mul

/-- Realification of invertible matrices. -/
def ρ : GL (Fin n) ℂ →* GL (Fin n ⊕ Fin n) ℝ := Units.map realifyHom

theorem coe_ρ (g : GL (Fin n) ℂ) : ((ρ g : GL (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = realify (g : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem realify_injective : Function.Injective (realify (n := n)) := by
  intro M N h
  rw [realify, realify, fromBlocks_inj] at h
  obtain ⟨hre, -, him, -⟩ := h
  ext i j
  exact Complex.ext (congrFun (congrFun hre i) j) (congrFun (congrFun him i) j)

theorem ρ_injective : Function.Injective (ρ (n := n)) := by
  intro g h e
  apply Units.ext
  apply realify_injective
  rw [← coe_ρ, ← coe_ρ, e]

theorem continuous_realify : Continuous (realify (n := n)) := by
  have hre : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.re :=
    continuous_id.matrix_map Complex.continuous_re
  have him : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.im :=
    continuous_id.matrix_map Complex.continuous_im
  exact Continuous.matrix_fromBlocks hre him.neg him hre

theorem continuous_ρ : Continuous (ρ (n := n)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_realify.comp Units.continuous_val, ?_⟩
  have e : (fun g : GL (Fin n) ℂ => (((ρ g)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) =
      fun g => realify ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    funext g
    rw [← map_inv, coe_ρ]
  rw [e]
  exact continuous_realify.comp Units.continuous_coe_inv

/-- Complex polynomials whose values at a unitary matrix are the real and imaginary parts of
its entries and of the entries of its inverse. -/
def rePoly (a b : Coordinate (Fin n)) : MvPolynomial (Coordinate (Fin n)) ℂ :=
  (X a + X b) * C (1 / 2)

/-- See `rePoly`. -/
def imPoly (a b : Coordinate (Fin n)) : MvPolynomial (Coordinate (Fin n)) ℂ :=
  (X a - X b) * C (1 / (2 * Complex.I))

/-- The substitution expressing the coordinates of the realification of a unitary matrix. -/
def subst : Coordinate (Fin n ⊕ Fin n) → MvPolynomial (Coordinate (Fin n)) ℂ
  | .entry (.inl i) (.inl j) => rePoly (.entry i j) (.inverseEntry j i)
  | .entry (.inl i) (.inr j) => -imPoly (.entry i j) (.inverseEntry j i)
  | .entry (.inr i) (.inl j) => imPoly (.entry i j) (.inverseEntry j i)
  | .entry (.inr i) (.inr j) => rePoly (.entry i j) (.inverseEntry j i)
  | .inverseEntry (.inl i) (.inl j) => rePoly (.inverseEntry i j) (.entry j i)
  | .inverseEntry (.inl i) (.inr j) => -imPoly (.inverseEntry i j) (.entry j i)
  | .inverseEntry (.inr i) (.inl j) => imPoly (.inverseEntry i j) (.entry j i)
  | .inverseEntry (.inr i) (.inr j) => rePoly (.inverseEntry i j) (.entry j i)

theorem re_eq (z : ℂ) : (z + (starRingEnd ℂ) z) * (1 / 2) = (z.re : ℂ) := by
  rw [Complex.add_conj]
  push_cast
  ring

theorem im_eq (z : ℂ) : (z - (starRingEnd ℂ) z) * (1 / (2 * Complex.I)) = (z.im : ℂ) := by
  rw [Complex.sub_conj]
  push_cast
  field_simp

theorem inv_eq_star {x : GL (Fin n) ℂ} (hx : x ∈ unitaryUnits n) :
    ((x⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = star (x : Matrix (Fin n) (Fin n) ℂ) :=
  Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.mp (mem_unitaryUnits.mp hx))

theorem eval_subst {x : GL (Fin n) ℂ} (hx : x ∈ unitaryUnits n) (c : Coordinate (Fin n ⊕ Fin n)) :
    eval (values x) (subst c) = ((values (ρ x) c : ℝ) : ℂ) := by
  have hi : ∀ i j, (x⁻¹ : GL (Fin n) ℂ) j i = (starRingEnd ℂ) (x i j) := fun i j => by
    rw [inv_eq_star hx, Matrix.star_apply]
    rfl
  have hi' : ∀ i j, (x : Matrix (Fin n) (Fin n) ℂ) j i =
      (starRingEnd ℂ) ((x⁻¹ : GL (Fin n) ℂ) i j) := fun i j => by
    rw [hi, Complex.conj_conj]
  have hinv : ((ρ x)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) = ρ x⁻¹ := (map_inv ρ x).symm
  rcases c with ⟨a | a, b | b⟩ | ⟨a | a, b | b⟩ <;>
    simp only [subst, rePoly, imPoly, values, hinv, coe_ρ, realify, map_mul, map_add, map_sub,
      map_neg, eval_X, eval_C, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply, Complex.ofReal_neg] <;>
    first
    | rw [hi a b, re_eq]
    | rw [hi a b, im_eq]
    | rw [hi' a b, re_eq]
    | rw [hi' a b, im_eq]

theorem eval_aeval_subst {x : GL (Fin n) ℂ} (hx : x ∈ unitaryUnits n)
    (p : MvPolynomial (Coordinate (Fin n ⊕ Fin n)) ℝ) :
    eval (values x) (aeval subst p) = ((eval (values (ρ x)) p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, eval_C, eval_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Complex.ofReal_add]
  | mul_X p c hp => rw [map_mul, map_mul, hp, aeval_X, eval_subst hx, map_mul, eval_X,
      Complex.ofReal_mul]

/-- **Chevalley's theorem for compact groups of unitary matrices.** A compact subgroup `C` of
the unitary group is cut out, inside the unitary group, by complex polynomials in the entries
and the inverse entries: for every unitary `g ∉ C` there is such a polynomial vanishing on `C`
and not at `g`. -/
theorem exists_polynomial_separating (C : Subgroup (GL (Fin n) ℂ))
    (hC : IsCompact (C : Set (GL (Fin n) ℂ))) (hCU : C ≤ unitaryUnits n) {g : GL (Fin n) ℂ}
    (hgU : g ∈ unitaryUnits n) (hg : g ∉ C) :
    ∃ p : MvPolynomial (Coordinate (Fin n)) ℂ,
      (∀ c ∈ C, eval (values c) p = 0) ∧ eval (values g) p ≠ 0 := by
  have hCc : IsCompact ((C.map ρ : Subgroup (GL (Fin n ⊕ Fin n) ℝ)) :
      Set (GL (Fin n ⊕ Fin n) ℝ)) := by
    rw [Subgroup.coe_map]
    exact hC.image continuous_ρ
  have hgC : ρ g ∉ C.map ρ := by
    rintro ⟨c, hc, he⟩
    rw [ρ_injective he] at hc
    exact hg hc
  obtain ⟨q, hq0, hq1⟩ := Langlands.Group.CompactMatrixZariski.exists_polynomial_separating
    (C.map ρ) hCc hgC
  refine ⟨aeval subst q, fun c hc => ?_, ?_⟩
  · rw [eval_aeval_subst (hCU hc), hq0 _ ⟨c, hc, rfl⟩, Complex.ofReal_zero]
  · rw [eval_aeval_subst hgU]
    exact_mod_cast hq1

end Langlands.Group.UnitaryChevalley
