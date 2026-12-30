import Langlands.Endoscopy.GeometricTransfer.TwistedTraceProjection
import Langlands.GroupScheme.Reductive.LinearlyReductiveIntegral
import Langlands.GroupScheme.JordanComponents.ClosedLift

/-! # Regular functions and twisted traces -/

noncomputable section
open Set CategoryTheory Opposite AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.TwistedTrace
open SimultaneousTransfer Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.AffineLinearEmbedding Langlands.GroupScheme.LinearReductivity

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {B : CommAlgCat.{u} (CommRingCat.of F)} (j : (algSpec (CommRingCat.of F)).obj (Opposite.op B) ≅ G.X)
  {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

/-- Evaluation in an affine presentation of the group. -/
def evaluate (x : rationalPoints G) : B →ₐ[F] F :=
  (((corepresentableBy G j).homEquiv (Y := CommAlgCat.of F F)).symm
    (rationalPointEquiv F G.X x)).hom

theorem matrix_entry (x : rationalPoints G) (a b : Fin n) :
    evaluate j x ((univMatrix j ρ).val a b) = (ρ.rationalMatrix x).val a b := by
  exact congrArg (fun M : GL (Fin n) F => M.val a b)
    ((affineMatrix_eq_map j ρ (CommAlgCat.of F F) (rationalPointEquiv F G.X x)).symm.trans
      (JordanComponents.rationalMatrix_eq_affineMatrix ρ x).symm)

/-- Regular function for the trace of a translated matrix. -/
def coordinate (A : Matrix (Fin n) (Fin n) F) : B :=
  ∑ a, ∑ b, A b a • (univMatrix j ρ).val a b

theorem evaluate_coordinate (A : Matrix (Fin n) (Fin n) F) (x : rationalPoints G) :
    evaluate j x (coordinate j ρ A) = ((ρ.rationalMatrix x).val * A).trace := by
  simp only [coordinate, map_sum, map_smul, matrix_entry, smul_eq_mul, trace,
    diag_apply, Matrix.mul_apply, mul_comm]

private theorem exists_trace_coefficient {z : B}
    (hz : z ∈ Submodule.span F (range fun p : Fin n × Fin n => (univMatrix j ρ).val p.1 p.2)) :
    ∃ A : Matrix (Fin n) (Fin n) F, ∀ x : rationalPoints G,
      ((ρ.rationalMatrix x).val * A).trace = evaluate j x z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a,b⟩, rfl⟩ := hz
    refine ⟨Matrix.single b a 1, fun x => ?_⟩
    rw [trace_mul_single, matrix_entry]
    simp
  | zero => exact ⟨0, fun x => by rw [mul_zero, trace_zero, map_zero]⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨A, hA⟩ := h₁
    obtain ⟨B', hB⟩ := h₂
    exact ⟨A + B', fun x => by rw [mul_add, trace_add, hA, hB, map_add]⟩
  | smul a _ _ h =>
    obtain ⟨A, hA⟩ := h
    exact ⟨a • A, fun x => by rw [Matrix.mul_smul, trace_smul, hA, map_smul]⟩

/-- A single representation realizes a finite set of functions as trace coefficients. -/
theorem finite_coefficients (S : Finset B) :
    ∃ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)), ∀ z ∈ S,
      ∃ A : Matrix (Fin n) (Fin n) F, ∀ x : rationalPoints G,
        ((ρ.rationalMatrix x).val * A).trace = evaluate j x z := by
  let e := corepresentableBy G j
  let : Field (CommRingCat.of F) := inferInstanceAs (Field F)
  let := (bialgebra e).toCoalgebra
  obtain ⟨n, M, hM, h1, hs⟩ :=
    exists_matrix_coefficients (K := CommRingCat.of F) (B := B) S
  refine ⟨n, coeffRep G j M hM h1, fun z hz => exists_trace_coefficient j _ ?_⟩
  erw [univMatrix_coeffRep j M hM h1]
  exact hs hz

theorem exists_trace_of_regular [IsAlgClosed F] [CharZero F] (hG : IsConnectedReductive G)
    (α : G ≅ G) {I : Type*} (x : I → rationalPoints G) (c : I → F) (z : B)
    (hz : ∀ i g, evaluate j ((rationalTwist α).conj g (x i)) z = c i) :
    ∃ T : TwistedTrace α, ∀ i, T.value (x i) = c i := by
  classical
  obtain ⟨_, ρ, hρ⟩ := finite_coefficients j {z}
  obtain ⟨A, hA⟩ := hρ z (Finset.mem_singleton_self _)
  exact exists_trace_on α ρ hG x c A fun i g => (hA _).trans (hz i g)

end Langlands.Endoscopy.GeometricTransfer.TwistedTrace
