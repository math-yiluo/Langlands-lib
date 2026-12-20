import Langlands.Endoscopy.Classical.ReflectionIsometry

/-! # The two mixed copies and the Asai sign on the unitary adjoint quotient -/
noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Unitary
open Matrix Module
open scoped Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Grades (I J : Type) := Mat I J × Mat I J × Sq I
abbrev full (I J : Type) := (⊤ : Submodule ℂ (Ambient I J))

variable (q : Form J)

/-- Identify the second mixed copy so that the nontrivial coset acts by an exchange. -/
def second (I : Type) : Mat I J ≃ₗ[ℂ] Mat J I where
  toFun P := -(P * q.H.val)ᵀ
  invFun Q := -Qᵀ * q.H.inv
  left_inv P := by simp only [transpose_neg, transpose_transpose, neg_neg, Matrix.mul_assoc,
    q.H.val_inv, Matrix.mul_one]
  right_inv Q := by simp only [Matrix.mul_assoc, q.H.inv_val, Matrix.mul_one, transpose_neg,
    transpose_transpose, neg_neg]
  map_add' := by intros; simp [Matrix.add_mul, add_comm]
  map_smul' := by intros; simp

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
def allCoordinates (I J : Type) : coordinates (full I J) ≃ₗ[ℂ] Triple I J where
  toFun x := x.val
  invFun x := ⟨x, Submodule.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairing (I : Type) [Fintype I] : Grades I J ≃ₗ[ℂ] Dual ℂ (coordinates (full I J)) :=
  let rest := (((second q I).trans (trDual J I)).prodCongr (trDual I I)).trans
    (dualProdDualEquivDual ℂ _ _)
  ((trDual I J).prodCongr rest).trans
    ((dualProdDualEquivDual ℂ _ _).trans (allCoordinates I J).dualMap)

omit [DecidableEq I] in
theorem pairing_apply (p : Grades I J) (x : coordinates (full I J)) :
    pairing q I p x = trace (p.1 * x.val.1) +
      (trace (second q I p.2.1 * x.val.2.1) + trace (p.2.2 * x.val.2.2)) := rfl

variable (w : Exchange I) (R : Submodule ℂ (Sq J))

theorem exchange_full (X : Ambient I J) : w.ad J X ∈ full I J ↔ X ∈ full I J := by simp [full]

def gradesEquiv : Grades I J ≃ₗ[ℂ] Dual ℂ ((w.pulled (full I J) R) ⧸ w.overlap (full I J) R) :=
  (pairing q I).trans (w.quotient _ R (exchange_full w)).dualMap

variable (g : (Sq I)ˣ) (m : (Sq J)ˣ) (u : (Sq I)ˣ)

def conjugateInv : Sq J := q.H.val * m.valᵀ * q.H.inv

def action (p : Grades I J) : Grades I J :=
  (g.val * p.1 * m.inv, u.val * p.2.1 * conjugateInv q m, g.val * p.2.2 * u.valᵀ)

theorem second_action (S : Mat I J) :
    second q I (u.val * S * conjugateInv q m) = m.val * second q I S * u.valᵀ := by
  change -(_ * q.H.val)ᵀ = m.val * (-(S * q.H.val)ᵀ) * u.valᵀ
  simp only [conjugateInv, Matrix.mul_assoc, q.H.inv_val, Matrix.mul_one,
    transpose_mul, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg]

theorem preserves (hR : ∀ D ∈ R, residualAd m D ∈ R) :
    w.Preserves (full I J) R (inverseLevi g m u) := by
  exact w.preserves_of_lower _ R (exchange_full w) (inverseLevi g m u) _ _
    (inverseLevi_lower g m u) (fun _ _ => Submodule.mem_top) (by simp [transform]) hR

set_option maxHeartbeats 640000 in
theorem intertwine (hR : ∀ D ∈ R, residualAd m D ∈ R) (p : Grades I J) :
    (w.descend _ _ _ (preserves w R g m u hR)).dualMap (gradesEquiv q w R p) =
      gradesEquiv q w R (action q g m u p) := by
  apply w.dual_test (full I J) R (exchange_full w) (inverseLevi g m u) (preserves w R g m u hR)
    (pairing q I p) (pairing q I (action q g m u p))
  intro x
  rw [pairing_apply, pairing_apply, Exchange.project_val]
  simp only [inverseLevi_lower, read_lower, transform, action, second_action]
  rw [trace_move, trace_move, trace_move]

def invGram (I : Type) [DecidableEq I] : Ambient I J :=
  block 0 0 (q.ε • 1) 0 q.H.inv 0 1 0 0

theorem gram_inv (I : Type) [Fintype I] [DecidableEq I] :
    q.gram I * invGram q I = 1 ∧ invGram q I * q.gram I = 1 := by
  simp only [Form.gram, invGram, block_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, Matrix.smul_mul, smul_smul, q.sign, one_smul,
    q.H.val_inv, q.H.inv_val, block_one, and_self]

/-- Differential of the pinned inverse transpose on the dual GL. -/
def theta (I : Type) [Fintype I] [DecidableEq I] : Module.End ℂ (Ambient I J) where
  toFun X := -(q.gram I * Xᵀ * invGram q I)
  map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul, add_comm]
  map_smul' := by intros; simp

def residualTheta (D : Sq J) : Sq J := -(q.H.val * Dᵀ * q.H.inv)

def flipLower (x : Triple I J) : Triple I J :=
  (-(q.H.val * x.2.1ᵀ), -(q.ε • (x.1ᵀ * q.H.inv)), -(q.ε • x.2.2ᵀ))

theorem theta_lower (x : Triple I J) (D : Sq J) :
    theta q I (lower x D) = lower (flipLower q x) (residualTheta q D) := by
  simp [theta, lower, Form.gram, invGram, block_transpose, block_mul, block_neg,
    residualTheta, flipLower, Matrix.smul_mul]

theorem theta_preserves (hR : ∀ D ∈ R, residualTheta q D ∈ R) :
    w.Preserves (full I J) R (theta q I) := by
  exact w.preserves_of_lower _ R (exchange_full w) (theta q I) _ _
    (theta_lower q) (fun _ _ => Submodule.mem_top) (by simp [flipLower]) hR

/-- The action of the pinning involution on the two grades. -/
def flip (p : Grades I J) : Grades I J := (p.2.1, p.1, -q.ε • p.2.2ᵀ)

omit [Fintype I] [DecidableEq I] in
theorem flip_twice : Function.Involutive (flip (I := I) q) := by
  intro p
  simp only [flip, transpose_smul, transpose_transpose, smul_smul, q.square_sign, one_smul]

omit [DecidableEq I] in
theorem trace_second (S : Mat I J) (A : Mat J I) :
    trace (second q I S * (-(q.ε • (Aᵀ * q.H.inv)))) = trace (S * A) := by
  change trace ((-(S * q.H.val)ᵀ) * _) = _
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_smul, transpose_mul, q.symm,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, q.sign, one_smul, trace_mul_cycle',
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, q.H.inv_val, Matrix.one_mul, trace_transpose_mul]

omit [DecidableEq I] in
theorem trace_first (P : Mat I J) (C : Mat I J) :
    trace (P * (-(q.H.val * Cᵀ))) = trace (second q I P * C) := by
  change _ = trace ((-(P * q.H.val)ᵀ) * C)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.neg_mul, trace_neg, trace_neg,
    ← trace_transpose_mul (P * q.H.val) Cᵀ, transpose_transpose]

omit [DecidableEq I] in
theorem trace_pure (Z B : Sq I) : trace (Z * (-(q.ε • Bᵀ))) = trace ((-q.ε • Zᵀ) * B) := by
  rw [Matrix.mul_neg, Matrix.mul_smul, neg_smul, Matrix.neg_mul, Matrix.smul_mul,
    trace_neg, trace_neg, trace_smul, trace_smul, ← trace_transpose_mul Z Bᵀ, transpose_transpose]

set_option maxHeartbeats 640000 in
theorem intertwine_theta (hR : ∀ D ∈ R, residualTheta q D ∈ R) (p : Grades I J) :
    (w.descend _ _ _ (theta_preserves q w R hR)).dualMap (gradesEquiv q w R p) =
      gradesEquiv q w R (flip q p) := by
  apply w.dual_test (full I J) R (exchange_full w) (theta q I) (theta_preserves q w R hR)
    (pairing q I p) (pairing q I (flip q p))
  intro x
  rw [pairing_apply, pairing_apply, Exchange.project_val]
  simp only [theta_lower, read_lower, flipLower, flip]
  rw [trace_first, trace_second, trace_pure, add_left_comm]


/-- The residual pinned automorphism. -/
def conjugate : (Sq J)ˣ where
  val := q.H.val * m.invᵀ * q.H.inv
  inv := conjugateInv q m
  val_inv := by
    simp only [conjugateInv, Matrix.mul_assoc, ← Matrix.mul_assoc q.H.inv q.H.val, q.H.inv_val,
      Matrix.one_mul, ← Matrix.mul_assoc m.invᵀ m.valᵀ, ← transpose_mul, m.val_inv,
      transpose_one, q.H.val_inv]
  inv_val := by
    simp only [conjugateInv, Matrix.mul_assoc, ← Matrix.mul_assoc q.H.inv q.H.val, q.H.inv_val,
      Matrix.one_mul, ← Matrix.mul_assoc m.valᵀ m.invᵀ, ← transpose_mul, m.inv_val,
      transpose_one, q.H.val_inv]

theorem inv_symm : q.H.invᵀ = q.ε • q.H.inv := by
  calc
    _ = q.H.invᵀ * q.H.valᵀ * (q.ε • q.H.inv) := by
      rw [Matrix.mul_assoc, q.symm]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, q.sign,
        one_smul, q.H.val_inv, Matrix.mul_one]
    _ = _ := by rw [← transpose_mul, q.H.val_inv, transpose_one, Matrix.one_mul]

theorem conjugateInv_twice : conjugateInv q (conjugate q m) = m.inv := by
  change q.H.val * (q.H.val * m.invᵀ * q.H.inv)ᵀ * q.H.inv = _
  rw [transpose_mul, transpose_mul, transpose_transpose, q.symm, inv_symm]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, q.sign, one_smul]
  rw [← Matrix.mul_assoc, q.H.val_inv, Matrix.one_mul, Matrix.mul_assoc, q.H.val_inv, Matrix.mul_one]

theorem flip_action (p : Grades I J) :
    flip q (action q g m u p) = action q u (conjugate q m) g (flip q p) := by
  simp only [flip, action, conjugateInv_twice, transpose_mul, transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rfl

theorem action_one (p : Grades I J) : action q 1 1 1 p = p := by
  have h : (1 : (Sq J)ˣ).inv = 1 := rfl
  simp only [action, conjugateInv, Units.val_one, h, transpose_one,
    Matrix.mul_one, Matrix.one_mul, q.H.val_inv]

theorem action_mul (g' : (Sq I)ˣ) (m' : (Sq J)ˣ) (u' : (Sq I)ˣ) (p : Grades I J) :
    action q (g * g') (m * m') (u * u') p = action q g m u (action q g' m' u' p) := by
  have hm : conjugateInv q (m*m') = conjugateInv q m' * conjugateInv q m := by
    unfold conjugateInv
    rw [Units.val_mul, transpose_mul, Matrix.mul_assoc _ _ (q.H.val * m.valᵀ * _),
      ← Matrix.mul_assoc q.H.inv, ← Matrix.mul_assoc q.H.inv, q.H.inv_val, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have h : (m*m').inv = m'.inv * m.inv := rfl
  simp only [action, hm, h, Units.val_mul, transpose_mul, Matrix.mul_assoc]

theorem weight (z : ℂ) (g' u' : (Sq I)ˣ) (hg : g'.val = z • g.val)
    (hu : u'.val = z • u.val) (p : Grades I J) :
    action q g' m u' p = (z • (action q g m u p).1, z • (action q g m u p).2.1,
      z^2 • (action q g m u p).2.2) := by
  simp only [action, hg, hu, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pow_two]

omit [DecidableEq I] in
/-- For the alternating antidiagonal pinning the form sign is $(-1)^{N-1}$.
Using $N+1$ gives the same sign and includes residual dimension zero. -/
theorem asai_sign (h : q.ε = (-1 : ℂ) ^ (Fintype.card J + 1)) (p : Grades I J) :
    (flip q p).2.2 = (-1 : ℂ) ^ (2 * Fintype.card I + Fintype.card J) • p.2.2ᵀ := by
  simp [flip,h,pow_add,pow_mul]

end Langlands.Endoscopy.ClassicalReflection.Unitary
