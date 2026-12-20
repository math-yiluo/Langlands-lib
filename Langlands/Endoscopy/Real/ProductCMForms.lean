import Langlands.Endoscopy.Real.ProductCMArtin
import Langlands.Endoscopy.Parameter.ParityMatrix

/-! # Invariant forms on the finite standard coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Parameter GeneralLinear

universe u
variable {K : Type u} [Field K] [NumberField K] {v : FinitePlace K} {s : Shape}

/-- Each coordinate pairs with its reciprocal. Reversing the order of a pair
multiplies its coefficient by the sign `ε`. -/
structure Matching {I : Type} (χ : I → Quasi v) (ε : ℂ) where
  sign : ε = 1 ∨ ε = -1
  mate : I → I
  twice : Function.Involutive mate
  coeff : I → ℂˣ
  flip : ∀ i, (coeff (mate i) : ℂ) = ε * (coeff i : ℂ)
  reciprocal : ∀ i x, χ i x * χ (mate i) x = 1

namespace Matching

variable {n : ℕ} {χ : Fin n → Quasi v} {ε : ℂ} (M : Matching χ ε)

/-- Invertible Gram matrix with one nonzero entry in each row and column. -/
def gram : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Iwasawa.diagonalUnits M.coeff * permutation n ℂ M.twice.toPerm

theorem gram_entry (i j : Fin n) : M.gram.val i j =
    if M.mate j = i then (M.coeff i : ℂ) else 0 := by
  rw [gram, Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul,
    permutation_entry]
  change _ * (if M.mate j = i then (1 : ℂ) else 0) = _
  split <;> simp

theorem invariant (x : (FiniteCompletion K v)ˣ) :
    let A := Matrix.diagonal fun i => (χ i x : ℂ)
    Aᵀ * M.gram.val * A = M.gram.val := by
  dsimp only
  rw [Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, gram_entry]
  split
  · next h =>
      subst i
      have he : (χ j x : ℂ) * (χ (M.mate j) x : ℂ) = 1 :=
        congrArg Units.val (M.reciprocal j x)
      rw [mul_comm _ (χ j x : ℂ), ← mul_assoc, he, one_mul]
  · simp

theorem transpose : M.gram.valᵀ = ε • M.gram.val := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.smul_apply, gram_entry, gram_entry, smul_eq_mul]
  by_cases h : M.mate j = i
  · subst i
    rw [ite_eq_left (M.twice j), ite_eq_left rfl]
    exact (congrArg (fun k => (M.coeff k : ℂ)) (M.twice j)).symm.trans (M.flip _)
  · have hn : M.mate i ≠ j := fun e => h ((congrArg M.mate e.symm).trans (M.twice i))
    rw [ite_eq_right h, ite_eq_right hn, mul_zero]

include M

theorem matrixParity (e : RecAt v) :
    HasMatrixParity (.untwisted _) (diagonalRep e χ).val ε := by
  refine ⟨M.sign, M.gram, ?_, ?_⟩
  · rintro ⟨w, d⟩
    exact M.invariant (artin v e w)
  · change _ = ε • (_ * ((diagonalRep e χ).val 1).val)
    rw [map_one, Units.val_one, mul_one, M.transpose]

theorem parity (e : RecAt v) : HasParity (.untwisted _) (diagonalRep e χ).val ε :=
  (parityMatrix _ _ _ _ _).mpr (M.matrixParity e)

/-- The identity form when all coordinates are self-inverse. -/
def identity {I : Type} (ψ : I → Quasi v) (h : ∀ i x, ψ i x * ψ i x = 1) :
    Matching ψ 1 where
  sign := .inl rfl
  mate := id
  twice _ := rfl
  coeff _ := 1
  flip _ := (one_mul _).symm
  reciprocal := h

/-- A reciprocal pair supports both parities. -/
def plane (ψ : Fin 2 → Quasi v) (h : ∀ x, ∏ j, ψ j x = 1) (δ : ℂˣ)
    (hδ : δ = 1 ∨ δ = -1) : Matching ψ (δ : ℂ) where
  sign := by rcases hδ with rfl | rfl <;> simp
  mate := Equiv.swap 0 1
  twice j := Equiv.swap_apply_self _ _ j
  coeff := ![1, δ]
  flip j := by rcases hδ with rfl | rfl <;> fin_cases j <;> simp
  reciprocal j x := by
    have h' := h x
    rw [Fin.prod_univ_two] at h'
    fin_cases j
    · simpa using h'
    · simpa [mul_comm] using h'

end Matching

private theorem finite_sq {η : HeckeCharacter K} (h : η ^ 2 = 1)
    (x : (FiniteCompletion K v)ˣ) : η.finiteComponent v x * η.finiteComponent v x = 1 := by
  rw [sq] at h
  exact congrArg (fun ξ : HeckeCharacter K => ξ (finiteClassInclusion K v x)) h

namespace AuxiliaryField.LocalPair

variable {L : AuxiliaryField K} {χ : HeckeCharacter L.E} (P : L.LocalPair v χ)

theorem quadratic (h : ¬ L.Split v) (j : Fin 2) (x : (FiniteCompletion K v)ˣ) :
    P.coord j x * P.coord j x = 1 := by
  have ha := P.det x
  rw [Fin.prod_univ_two, P.twist h, ContinuousMonoidHom.mul_apply, ← mul_assoc] at ha
  have hb : P.coord 0 x * P.coord 0 x = 1 := mul_right_cancel (ha.trans (one_mul _).symm)
  fin_cases j
  · exact hb
  · change P.coord 1 x * P.coord 1 x = 1
    rw [P.twist h, ContinuousMonoidHom.mul_apply, mul_mul_mul_comm, hb,
      finite_sq L.determinant_sq, one_mul]

/-- Use the hyperbolic plane at split places and the diagonal form elsewhere. -/
def matching : Matching P.coord 1 := by
  by_cases h : L.Split v
  · exact Matching.plane P.coord (fun x => (P.det x).trans (by rw [L.determinant_of_split v h]; rfl))
      1 (.inl rfl)
  · exact Matching.identity P.coord (P.quadratic h)

end AuxiliaryField.LocalPair

/-- The sign of the form in the standard representation. -/
def formSign (c : Kind) : ℂ := if c = .symplectic then -1 else 1

private def blockMatching (c : Kind) (η : Quasi v) (hη : ∀ x, η x * η x = 1)
    (P : c = .orthogonal → Fin 2 → Quasi v) (a : c = .symplectic → ℂˣ)
    (B : ∀ h, Matching (P h) 1) : Matching (block c η P a) (formSign c) := by
  cases c with
  | line _ => exact Matching.identity (fun _ => η) fun _ => hη
  | orthogonal => exact B rfl
  | symplectic => exact Matching.plane _ (inversePair_det (a rfl)) (-1) (.inr rfl)

namespace Family

variable (F : Family K (Negative s))
  {χ : ∀ i : Orthogonal s, HeckeCharacter (F.planes.ext i).E}
  (P : ∀ i, (F.planes.ext i).LocalPair v (χ i)) (a : Symplectic s → ℂˣ)

def matching (i : s.I) : Matching (F.coordinates P a i) (formSign (s.kind i)) :=
  blockMatching (s.kind i) ((F.rowDet i).finiteComponent v) (finite_sq (F.rowDet_sq i))
    (fun h => (P ⟨i, h⟩).coord) (fun h => a ⟨i, h⟩) (fun h => (P ⟨i, h⟩).matching)

theorem parity (e : RecAt v) (i : s.I) :
    HasParity (.untwisted _) (diagonalRep e (F.coordinates P a i)).val (formSign (s.kind i)) :=
  (F.matching P a i).parity e

end Family
end Langlands.Endoscopy.Real.ProductGlobalization.CM
