import Langlands.Global.HermitianUnitaryPlane

/-! # Stabilizer displacements in dual Gram coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Matrix
open scoped TensorProduct
namespace Langlands.Global.WeilSiegel

section Gram
variable {B D ι : Type} [Ring B] [Algebra ℚ B] [DivisionRing D] [Algebra ℚ D]
    [Fintype ι] [DecidableEq ι] (e : B ≃ₐ[ℚ] Matrix ι ι D) (d : ι → Dˣ)
local notation "M" => Matrix ι ι D
local notation "H" => diagonalGramUnit d

/-- The matrix chart on columns multiplied by their Gram matrix. -/
def dualGramChart : B ≃ₐ[ℚ] M :=
  e.trans (MulSemiringAction.toAlgEquiv ℚ M (ConjAct.toConjAct H))

theorem dualGramChart_apply (x : B) :
    dualGramChart e d x = (H : M) * e x * (↑H⁻¹ : M) := rfl

variable {e d} {τ : AlgebraInvolution ℚ B} {θ : AlgebraInvolution ℚ D}

/-- Conjugation by a hermitian Gram matrix changes the Gram matrix to its inverse. -/
theorem dualGramChart_adjoint (h : IsMatrixAdjoint τ θ e (diagonalGramUnit d)) :
    IsDiagonalChart τ θ (dualGramChart e d) (fun i => (↑(d i)⁻¹ : D)) := by
  refine ⟨fun i => (d i)⁻¹.isUnit, fun x => ?_⟩
  let G := diagonalGramUnit d
  let s := θ.matrixStar ι
  have hh : s (G:M) = G := h.hermitian
  have hi : s (↑G⁻¹:M) = (↑G⁻¹:M) := by
    apply G.isUnit.mul_left_cancel
    conv_lhs => rw [← hh, ← s.apply_mul, Units.inv_mul, s.apply_one]
    exact G.mul_inv.symm
  rw [dualGramChart_apply,dualGramChart_apply]
  change s ((G:M) * e x * (↑G⁻¹:M)) * (↑G⁻¹:M) =
    (↑G⁻¹:M) * ((G:M) * e (τ x) * (↑G⁻¹:M))
  rw [s.apply_mul,s.apply_mul,hi,hh,show s (e x) * G = (G:M) * e (τ x) from h.adjoint x]
  simp only [← mul_assoc,Units.inv_mul,one_mul]

/-- Express the dual action using a reference Gram matrix and the relative
coefficient on the left of the variable. -/
theorem tensorMatrixChart_dualGram (k : ι → Dˣ) (a : B)
    (ha : (diagonalGramUnit k : M) * e a = diagonalGramUnit d)
    (S : Type) [CommRing S] [Algebra ℚ S] (z : S ⊗[ℚ] B) :
    tensorMatrixChart (dualGramChart e d) S z =
      Matrix.diagonal (fun i => (1:S) ⊗ₜ[ℚ] (k i:D)) *
        tensorMatrixChart e S (((1:S) ⊗ₜ[ℚ] a) * z) *
        Matrix.diagonal (fun i => (1:S) ⊗ₜ[ℚ] (↑(d i)⁻¹:D)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,mul_add,map_add,mul_add,add_mul,hx,hy]
  | tmul t x =>
    have he : dualGramChart e d x = (diagonalGramUnit k : M) * e (a*x) * (↑(diagonalGramUnit d)⁻¹:M) := by
      rw [dualGramChart_apply, _root_.map_mul, ← mul_assoc, ha]
    ext i j
    rw [tensorMatrixChart_tmul,he,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    change t ⊗ₜ[ℚ] (Matrix.diagonal (fun l => (k l:D)) * e (a*x) *
      Matrix.diagonal (fun l => (↑(d l)⁻¹:D))) i j = _
    simp only [mul_diagonal,diagonal_mul,tensorMatrixChart_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
end Gram

section Plane
variable {R B D ι : Type} [CommRing R] [Ring B] [Ring D] [Algebra R B] [Algebra R D]
    {τ : AlgebraInvolution R B} {θ : AlgebraInvolution R D}
local notation "V" => ((ι → D) × D × D)
local notation "W" => (Option ι → D)
local notation "M" => Matrix (Option ι) (Option ι) D

/-- Coordinates obtained by pairing a plane vector with the diagonal columns. -/
def planeDualColumn (θ : AlgebraInvolution R D) (c : ι → D) (b : D) (v : V) : W :=
  fun i => i.elim (θ b * v.2.1 + v.2.2) (fun j => c j * v.1 j)

/-- Insert a column in the orthogonal complement of the level vector. -/
def planeInsert (b : D) (x : W) : V := (fun j => x (some j), x none, b * x none)

/-- Read off the diagonal column and the first isotropic coordinate. -/
def planeRead (v : V) : W := fun i => i.elim v.2.1 v.1

theorem planeRead_insert (b : D) (x : W) : planeRead (planeInsert b x) = x := by
  funext i
  cases i <;> rfl

/-- Test vectors in the span of the diagonal block and the last isotropic vector. -/
def planeTest (u : ι → D) (x : W) : V := (fun j => u j * x (some j),0,x none)

theorem planeDualColumn_test (θ : AlgebraInvolution R D) (b : D)
    {c u : ι → D} (hu : ∀ i, c i * u i = 1) (x : W) :
    planeDualColumn θ c b (planeTest u x) = x := by
  funext i
  cases i <;> simp [planeDualColumn,planeTest,← mul_assoc,hu]

variable [Fintype ι] [DecidableEq ι] {d : Option ι → D} {e : B ≃ₐ[R] Matrix (Option ι) (Option ι) D}
    (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)

theorem IsDiagonalChart.planeDualColumn_coordinates (x : W × D) :
    planeDualColumn θ (d ∘ some) b (h.planeCoordinates b hb x) = Matrix.diagonal d *ᵥ x.1 := by
  funext i
  rw [mulVec_diagonal]
  cases i with
  | some j => rfl
  | none =>
    change θ b * (x.1 none + x.2) + (b * x.1 none - θ b * x.2) = d none * x.1 none
    rw [← hb,add_mul,mul_add]
    abel

/-- The displacement in the extended group factors through a single weighted
matrix on the smaller space. -/
theorem IsDiagonalChart.planeEquiv_displacement (g : τ.unitary) (A : M)
    (ha : e (g.val.val - 1) = A * Matrix.diagonal d) (v : V) :
    (h.planeEquiv b hb g).val.val v - v =
      planeInsert b (A *ᵥ planeDualColumn θ (d ∘ some) b v) := by
  obtain ⟨x,rfl⟩ := (h.planeCoordinates b hb).surjective v
  rw [h.planeEquiv_apply,h.planeDualColumn_coordinates,mulVec_mulVec,← ha,
    map_sub,_root_.map_one,sub_mulVec,one_mulVec,← map_sub]
  change h.planeCoordinates b hb (e g.val.val *ᵥ x.1 - x.1,x.2 - x.2) = _
  rw [sub_self]
  simp [planeCoordinates,planeDecomposition,planeInsert]

theorem IsDiagonalChart.planeEquiv_test (g : τ.unitary) (A : M)
    (ha : e (g.val.val - 1) = A * Matrix.diagonal d) {u : ι → D} (hu : ∀ i, d (some i) * u i = 1)
    (x : W) :
    planeRead ((h.planeEquiv b hb g).val.val (planeTest u x) - planeTest u x) = A *ᵥ x := by
  rw [h.planeEquiv_displacement b hb g A ha,planeRead_insert,planeDualColumn_test θ b (c := d ∘ some) hu]
end Plane
end Langlands.Global.WeilSiegel
