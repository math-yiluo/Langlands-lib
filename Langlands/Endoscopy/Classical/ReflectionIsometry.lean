import Langlands.Endoscopy.Classical.ReflectionQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # The two grades for symplectic and orthogonal dual groups -/
noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Matrix Module
open scoped Matrix

variable {I J : Type}

def square (I : Type) (δ : ℂ) : Submodule ℂ (Sq I) where
  carrier := {Z | Zᵀ = δ • Z}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change Aᵀ = δ • A at hA
    change Bᵀ = δ • B at hB
    change (A+B)ᵀ = δ • (A+B)
    rw [transpose_add,hA,hB,smul_add]
  smul_mem' := by
    intro z A hA
    change Aᵀ = δ • A at hA
    change (z • A)ᵀ = δ • (z • A)
    rw [transpose_smul,hA,smul_comm]

section Trace
variable [Fintype I] [Fintype J]

def trLinear (I J : Type) [Fintype I] [Fintype J] : Mat I J →ₗ[ℂ] Dual ℂ (Mat J I) where
  toFun X :=
    { toFun := fun Y => trace (X * Y)
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
  map_add' := by intros; apply LinearMap.ext; intro; simp [Matrix.add_mul]
  map_smul' := by intros; apply LinearMap.ext; intro; simp

def trDual (I J : Type) [Fintype I] [Fintype J] : Mat I J ≃ₗ[ℂ] Dual ℂ (Mat J I) :=
  LinearEquiv.ofInjectiveOfFinrankEq (trLinear I J)
    (fun _ _ h => Matrix.ext_iff_trace_mul_right.mpr (fun X => DFunLike.congr_fun h X))
    (by rw [Subspace.dual_finrank_eq, finrank_matrix, finrank_matrix, mul_comm (Fintype.card I)])

@[simp] theorem trDual_apply (X : Mat I J) (Y : Mat J I) : trDual I J X Y = trace (X * Y) := rfl

def squareLinear (I : Type) [Fintype I] (δ : ℂ) : square I δ →ₗ[ℂ] Dual ℂ (square I δ) :=
  ((square I δ).subtype.dualMap.comp (trLinear I I)).comp (square I δ).subtype

private theorem trace_project {δ : ℂ} (Z : square I δ) (X : Sq I) :
    trace (Z.val * (X + δ • Xᵀ)) = trace (Z.val * X) + trace (Z.val * X) := by
  have hz : Z.valᵀ = δ • Z.val := Z.property
  rw [Matrix.mul_add, trace_add, Matrix.mul_smul, ← Matrix.smul_mul, ← hz, trace_transpose_mul]

def squareDual (I : Type) [Fintype I] {δ : ℂ} (h : δ * δ = 1) :
    square I δ ≃ₗ[ℂ] Dual ℂ (square I δ) := by
  refine LinearEquiv.ofInjectiveOfFinrankEq (squareLinear I δ) ?_ Subspace.dual_finrank_eq.symm
  intro Z W he
  apply Subtype.ext
  rw [Matrix.ext_iff_trace_mul_right]
  intro X
  have hp : X + δ • Xᵀ ∈ square I δ := by
    change (X + δ • Xᵀ)ᵀ = δ • (X + δ • Xᵀ)
    rw [transpose_add, transpose_smul, transpose_transpose, smul_add, smul_smul, h, one_smul,
      add_comm]
  have he' := DFunLike.congr_fun he ⟨_,hp⟩
  change trace (Z.val * (X + δ • Xᵀ)) = trace (W.val * (X + δ • Xᵀ)) at he'
  rw [trace_project, trace_project, ← two_mul, ← two_mul] at he'
  exact mul_left_cancel₀ two_ne_zero he'

@[simp] theorem squareDual_apply {δ : ℂ} (h : δ * δ = 1) (Z W : square I δ) :
    squareDual I h Z W = trace (Z.val * W.val) := rfl

theorem trace_move (P : Mat I J) (A : Mat J I) (X : Sq I) (Y : Sq J) :
    trace (P * (Y * A * X)) = trace (X * P * Y * A) := by
  rw [trace_mul_cycle', Matrix.mul_assoc, Matrix.mul_assoc]

end Trace

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Gram matrix on the residual space with the symmetry sign made explicit. -/
structure Form (J : Type) [Fintype J] [DecidableEq J] where
  H : (Sq J)ˣ
  ε : ℂ
  sign : ε * ε = 1
  symm : H.valᵀ = ε • H.val

namespace Form
variable (q : Form J)

def gram (I : Type) [DecidableEq I] : Ambient I J :=
  block 0 0 1 0 q.H.val 0 (q.ε • 1) 0 0

def lie (I : Type) [Fintype I] [DecidableEq I] : Submodule ℂ (Ambient I J) where
  carrier := {X | Xᵀ * q.gram I = -(q.gram I * X)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change Xᵀ * _ = -(_ * X) at hX
    change Yᵀ * _ = -(_ * Y) at hY
    change (X+Y)ᵀ * _ = -(_ * (X+Y))
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, hX, hY, neg_add]
  smul_mem' := by
    intro z X hX
    change Xᵀ * _ = -(_ * X) at hX
    change (z • X)ᵀ * _ = -(_ * (z • X))
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hX, smul_neg]

theorem mem_coordinates (x : Triple I J) :
    x ∈ coordinates (q.lie I) ↔ x.2.1 = -(x.1ᵀ * q.H.val) ∧ x.2.2 ∈ square I (-q.ε) := by
  change (lower x 0)ᵀ * q.gram I = -(q.gram I * lower x 0) ↔ _ ∧ x.2.2ᵀ = -q.ε • x.2.2
  simp only [lower, gram, block_transpose, block_mul, transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, zero_add, add_zero,
    block_neg, block_inj, neg_zero, true_and, and_true, neg_smul]
  constructor
  · rintro ⟨hB,hC,_⟩
    refine ⟨by rw [hC, neg_neg], ?_⟩
    have := congrArg (q.ε • ·) hB
    rwa [smul_smul, q.sign, one_smul, smul_neg] at this
  · rintro ⟨hC,hB⟩
    rw [hB, hC, smul_neg, smul_smul, q.sign, one_smul, neg_neg, transpose_neg,
      transpose_mul, transpose_transpose, q.symm, Matrix.smul_mul, smul_neg, smul_smul,
      q.sign, one_smul]
    simp


theorem square_sign : (-q.ε) * (-q.ε) = 1 := by rw [neg_mul_neg, q.sign]

def independent (I : Type) [Fintype I] [DecidableEq I] :
    coordinates (q.lie I) ≃ₗ[ℂ] Mat J I × square I (-q.ε) where
  toFun x := (x.val.1, ⟨x.val.2.2, ((q.mem_coordinates _).mp x.property).2⟩)
  invFun x := ⟨(x.1,-(x.1ᵀ * q.H.val),x.2.val), (q.mem_coordinates _).mpr ⟨rfl,x.2.property⟩⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext ((q.mem_coordinates _).mp x.property).1.symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Grades (I : Type) := Mat I J × square I (-q.ε)

def pairing (I : Type) [Fintype I] [DecidableEq I] :
    q.Grades I ≃ₗ[ℂ] Dual ℂ (coordinates (q.lie I)) :=
  ((trDual I J).prodCongr (squareDual I q.square_sign)).trans
    ((dualProdDualEquivDual ℂ _ _).trans (q.independent I).dualMap)

theorem pairing_apply (p : q.Grades I) (x : coordinates (q.lie I)) :
    q.pairing I p x = trace (p.1 * x.val.1) + trace (p.2.val * x.val.2.2) := rfl

/-- A form-preserving exchange, allowing any dual change of basis between the wings. -/
def exchange (g : (Sq I)ˣ) : Exchange I :=
  ⟨g,⟨q.ε • g.invᵀ, q.ε • g.valᵀ,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, q.sign, one_smul,
      ← transpose_mul, g.val_inv, transpose_one],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, q.sign, one_smul,
      ← transpose_mul, g.inv_val, transpose_one]⟩⟩

theorem exchange_form (g : (Sq I)ˣ) :
    ((q.exchange g).matrix J).valᵀ * q.gram I * ((q.exchange g).matrix J).val = q.gram I := by
  simp only [exchange, Exchange.matrix, gram, block_transpose, block_mul, transpose_zero,
    transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    add_zero, transpose_smul, transpose_transpose, Matrix.mul_smul, smul_smul,
    q.sign, one_smul, g.inv_val, ← transpose_mul, smul_zero]

private theorem adjoint_lie (M : (Ambient I J)ˣ) (hM : M.valᵀ * q.gram I * M.val = q.gram I)
    (X : Ambient I J) (hX : X ∈ q.lie I) : M.val * X * M.inv ∈ q.lie I := by
  have h₁ : q.gram I * M.val = M.invᵀ * q.gram I := by
    calc
      _ = M.invᵀ * (M.valᵀ * q.gram I * M.val) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, M.val_inv,
          transpose_one, Matrix.one_mul]
      _ = _ := by rw [hM]
  have h₂ : M.valᵀ * q.gram I = q.gram I * M.inv := by
    calc
      _ = M.valᵀ * q.gram I * M.val * M.inv := by rw [Matrix.mul_assoc, M.val_inv, Matrix.mul_one]
      _ = _ := by rw [hM]
  change Xᵀ * q.gram I = -(q.gram I * X) at hX
  change (M.val * X * M.inv)ᵀ * q.gram I = -(q.gram I * (M.val * X * M.inv))
  rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc Xᵀ,
    hX, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc (q.gram I), ← Matrix.mul_assoc (q.gram I),
    h₁, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem exchange_lie (g : (Sq I)ˣ) (X : Ambient I J) :
    (q.exchange g).ad J X ∈ q.lie I ↔ X ∈ q.lie I := by
  let M := (q.exchange g).matrix J
  have hM := q.exchange_form g
  change M.valᵀ * q.gram I * M.val = q.gram I at hM
  refine ⟨fun h => ?_, q.adjoint_lie M hM X⟩
  have hi : M.invᵀ * q.gram I * M.inv = q.gram I := by
    calc
      _ = M.invᵀ * (M.valᵀ * q.gram I * M.val) * M.inv := by rw [hM]
      _ = _ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, M.val_inv, transpose_one,
          Matrix.one_mul, Matrix.mul_assoc, M.val_inv, Matrix.mul_one]
  have := q.adjoint_lie M⁻¹ hi _ h
  exact ((q.exchange g).ad J).symm_apply_apply X ▸ (show ((q.exchange g).ad J).symm
    ((q.exchange g).ad J X) ∈ q.lie I from this)

end Form

/-- Inverse diagonal Levi action on the ambient Lie algebra. -/
def inverseLevi (g : (Sq I)ˣ) (m : (Sq J)ˣ) (u : (Sq I)ˣ) : Module.End ℂ (Ambient I J) where
  toFun X := block g.inv 0 0 0 m.inv 0 0 0 u.valᵀ * X * block g.val 0 0 0 m.val 0 0 0 u.invᵀ
  map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp

def transform (g : (Sq I)ˣ) (m : (Sq J)ˣ) (u : (Sq I)ˣ) (x : Triple I J) : Triple I J :=
  (m.inv * x.1 * g.val, u.valᵀ * x.2.1 * m.val, u.valᵀ * x.2.2 * g.val)

def residualAd (m : (Sq J)ˣ) (D : Sq J) := m.inv * D * m.val

theorem inverseLevi_lower (g : (Sq I)ˣ) (m : (Sq J)ˣ) (u : (Sq I)ˣ) (x : Triple I J) (D : Sq J) :
    inverseLevi g m u (lower x D) = lower (transform g m u x) (residualAd m D) := by
  simp [inverseLevi, lower, block_mul, transform, residualAd]

def congrSquare (g : Sq I) {δ : ℂ} (Z : square I δ) : square I δ :=
  ⟨g * Z.val * gᵀ, by
    have hz : Z.valᵀ = δ • Z.val := Z.property
    change (g * Z.val * gᵀ)ᵀ = δ • (g * Z.val * gᵀ)
    rw [transpose_mul, transpose_mul, transpose_transpose, hz, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]⟩

namespace Form
variable (q : Form J) (g : (Sq I)ˣ) (m : (Sq J)ˣ)

def action (p : q.Grades I) : q.Grades I :=
  (g.val * p.1 * m.inv, congrSquare g.val p.2)

theorem transform_mem (hm : m.valᵀ * q.H.val * m.val = q.H.val)
    (x : Triple I J) (hx : x ∈ coordinates (q.lie I)) :
    transform g m g x ∈ coordinates (q.lie I) := by
  have h : m.invᵀ * q.H.val = q.H.val * m.val := by
    calc
      _ = m.invᵀ * (m.valᵀ * q.H.val * m.val) := by rw [hm]
      _ = _ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, m.val_inv,
          transpose_one, Matrix.one_mul]
  rw [q.mem_coordinates] at hx ⊢
  constructor
  · simp only [transform, hx.1, Matrix.mul_neg, Matrix.neg_mul, transpose_mul]
    simp only [Matrix.mul_assoc, h]
  · have hz := (congrSquare g.valᵀ ⟨_,hx.2⟩).property
    simpa only [congrSquare, transpose_transpose, transform] using hz


variable (s : (Sq I)ˣ) (R : Submodule ℂ (Sq J))
  (hm : m.valᵀ * q.H.val * m.val = q.H.val) (hR : ∀ D ∈ R, residualAd m D ∈ R)

include hm hR in
theorem preserves : (q.exchange s).Preserves (q.lie I) R (inverseLevi g m g) := by
  exact (q.exchange s).preserves_of_lower (q.lie I) R (q.exchange_lie s) (inverseLevi g m g) _ _
    (inverseLevi_lower g m g) (q.transform_mem g m hm) (by simp [transform]) hR

/-- The grades as functionals on the adjoint subquotient. -/
def gradesEquiv : q.Grades I ≃ₗ[ℂ]
    Dual ℂ (((q.exchange s).pulled (q.lie I) R) ⧸ (q.exchange s).overlap (q.lie I) R) :=
  (q.pairing I).trans ((q.exchange s).quotient _ R (q.exchange_lie s)).dualMap

set_option maxHeartbeats 640000 in
/-- Equivariance for every GL matrix and every residual isometry preserving
the refinement, including the isometry implementing the discriminant action. -/
theorem intertwine (hm : m.valᵀ * q.H.val * m.val = q.H.val)
    (hR : ∀ D ∈ R, residualAd m D ∈ R) (p : q.Grades I) :
    ((q.exchange s).descend _ _ _ (q.preserves g m s R hm hR)).dualMap (q.gradesEquiv s R p) =
      q.gradesEquiv s R (q.action g m p) := by
  apply (q.exchange s).dual_test (q.lie I) R (q.exchange_lie s) (inverseLevi g m g) (q.preserves g m s R hm hR)
    (q.pairing I p) (q.pairing I (q.action g m p))
  intro x
  rw [pairing_apply, pairing_apply, Exchange.project_val]
  simp only [inverseLevi_lower, read_lower, transform, action, congrSquare]
  rw [trace_move, trace_move]

theorem action_one (p : q.Grades I) : q.action 1 1 p = p := by
  apply Prod.ext
  · simp [action]
  · apply Subtype.ext
    simp [action,congrSquare]

theorem action_mul (g' : (Sq I)ˣ) (m' : (Sq J)ˣ) (p : q.Grades I) :
    q.action (g * g') (m * m') p = q.action g m (q.action g' m' p) := by
  apply Prod.ext
  · change (g.val * g'.val) * p.1 * (m'.inv * m.inv) = g.val * (g'.val * p.1 * m'.inv) * m.inv
    simp only [Matrix.mul_assoc]
  · apply Subtype.ext
    simp only [action, congrSquare, Units.val_mul, transpose_mul, Matrix.mul_assoc]

def gradeMap (I : Type) [Fintype I] [DecidableEq I] :
    (Sq I)ˣ × (Sq J)ˣ →* Module.End ℂ (q.Grades I) where
  toFun a :=
    { toFun := q.action a.1 a.2
      map_add' := by
        intro x y
        apply Prod.ext
        · simp [action, Matrix.mul_add, Matrix.add_mul]
        · apply Subtype.ext
          simp [action, congrSquare, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro z x
        apply Prod.ext
        · simp [action]
        · apply Subtype.ext
          simp [action, congrSquare] }
  map_one' := LinearMap.ext q.action_one
  map_mul' a b := LinearMap.ext (q.action_mul a.1 a.2 b.1 b.2)

/-- Central twisting acts with degrees one and two. -/
theorem weight (z : ℂ) (g' : (Sq I)ˣ) (hg : g'.val = z • g.val) (p : q.Grades I) :
    q.action g' m p = (z • (q.action g m p).1, z^2 • (q.action g m p).2) := by
  apply Prod.ext
  · simp only [action,hg,Matrix.smul_mul]
  · apply Subtype.ext
    simp only [action,congrSquare,hg,transpose_smul,Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pow_two, Submodule.coe_smul_of_tower]

end Form
end Langlands.Endoscopy.ClassicalReflection
