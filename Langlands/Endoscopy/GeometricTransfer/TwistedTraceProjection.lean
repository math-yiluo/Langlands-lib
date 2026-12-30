import Langlands.Endoscopy.GeometricTransfer.TwistedTrace
import Langlands.GroupScheme.FlagCoreOrbits
import Langlands.GroupScheme.Reductive.SemisimpleRepresentationCharZeroProof
import Langlands.GroupScheme.Reductive.CharZeroSemisimplicity.TangentStability
import Langlands.GroupScheme.MatrixRepresentation.Reindex
import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Invariant representatives of matrix coefficients on twisted orbits -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj Kronecker
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.TwistedTrace
open SimultaneousTransfer Langlands.GroupScheme

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (α : G ≅ G) {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

/-- Action on matrices by right inverse translation and left twisted translation. -/
def operatorRep : MatrixRepresentation G (Fin n × Fin n) :=
  ρ.dual.tensor (ρ.restrict α.hom)

/-- Evaluation of the operator action on rational points. -/
def translate (g : rationalPoints G) (A : Matrix (Fin n) (Fin n) F) :=
  (ρ.rationalMatrix (rationalPoints.mapEquiv α g)).val * A * (ρ.rationalMatrix g⁻¹).val

theorem action_vec (g : rationalPoints G) (A : Matrix (Fin n) (Fin n) F) :
    ((operatorRep α ρ).rationalMatrix g).val *ᵥ A.vec = (translate α ρ g A).vec := by
  unfold operatorRep translate
  rw [FlagCore.rationalMatrix_tensor, FlagCore.rationalMatrix_dual,
    MatrixRepresentation.rationalMatrix_restrict, kronecker_mulVec_vec, transpose_transpose]
  rfl

theorem translate_trace (g x : rationalPoints G) (A : Matrix (Fin n) (Fin n) F) :
    ((ρ.rationalMatrix x).val * translate α ρ g A).trace =
    ((ρ.rationalMatrix ((rationalTwist α).conj g x)).val * A).trace := by
  change _ = ((ρ.rationalMatrix (g⁻¹ * x * rationalPoints.mapEquiv α g)).val * A).trace
  unfold translate
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, trace_mul_cycle',
    ← mul_assoc, ← mul_assoc]

/-- The subspace of vectorized coefficients vanishing on a given set. -/
def vanish (X : Set (rationalPoints G)) : Submodule F (Fin n × Fin n → F) where
  carrier := {v | ∀ x ∈ X, ((ρ.rationalMatrix x).val * Matrix.of (fun i j => v (j, i))).trace = 0}
  zero_mem' := by
    intro x _
    change ((ρ.rationalMatrix x).val * 0).trace = 0
    rw [mul_zero, trace_zero]
  add_mem' := by
    intro v w hv hw x hx
    change ((ρ.rationalMatrix x).val * (Matrix.of (fun i j => v (j, i)) +
      Matrix.of (fun i j => w (j, i)))).trace = 0
    rw [mul_add, trace_add, hv x hx, hw x hx, add_zero]
  smul_mem' := by
    intro a v hv x hx
    change ((ρ.rationalMatrix x).val * (a • Matrix.of (fun i j => v (j, i)))).trace = 0
    rw [Matrix.mul_smul, trace_smul, hv x hx, smul_zero]

theorem vec_mem (X : Set (rationalPoints G)) (A : Matrix (Fin n) (Fin n) F) :
    A.vec ∈ vanish ρ X ↔ ∀ x ∈ X, ((ρ.rationalMatrix x).val * A).trace = 0 := Iff.rfl

variable [IsAlgClosed F] [CharZero F] (hG : IsConnectedReductive G)
  (X : Set (rationalPoints G)) (hX : ∀ g x, x ∈ X → (rationalTwist α).conj g x ∈ X)

include hG hX in
omit [CharZero F] in
theorem stable_vanish : (operatorRep α ρ).IsStableSubspace (vanish ρ X) := by
  have := hG.smooth
  have := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom
  apply MatrixRepresentation.isStableSubspace_of_rationalMatrix
  intro g v hv
  obtain ⟨A, rfl⟩ := Matrix.vec_bijective.surjective v
  rw [action_vec, vec_mem]
  intro x hx
  rw [translate_trace]
  exact (vec_mem ρ X A).mp hv _ (hX g x hx)

include hG hX in
/-- A matrix coefficient invariant on a union of twisted orbits agrees there
with a twisted trace of the same representation. -/
theorem exists_intertwiner (Q : Matrix (Fin n) (Fin n) F)
    (hQ : ∀ g x, x ∈ X → ((ρ.rationalMatrix ((rationalTwist α).conj g x)).val * Q).trace =
      ((ρ.rationalMatrix x).val * Q).trace) :
    ∃ A : Matrix (Fin n) (Fin n) F,
      (∀ g, A * (ρ.rationalMatrix g).val = (ρ.rationalMatrix (rationalPoints.mapEquiv α g)).val * A) ∧
      ∀ x ∈ X, ((ρ.rationalMatrix x).val * A).trace = ((ρ.rationalMatrix x).val * Q).trace := by
  have := hG.smooth
  have := hG.isAffineHom
  have hs : (operatorRep α ρ).IsSemisimple :=
    MatrixRepresentation.isSemisimple_of_fin_linearlyReductive
      ((charZeroReductiveSemisimpleRepresentation F G hG.connectedSpace).1.mp hG) _
  obtain ⟨W, hW, hcompl⟩ := ((operatorRep α ρ).isSemisimple_iff_exists_stable_complement.mp hs)
    _ (stable_vanish α ρ hG X hX)
  have hv : Q.vec ∈ vanish ρ X ⊔ W := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hv
  obtain ⟨A, rfl⟩ := Matrix.vec_bijective.surjective w
  have hA : ∀ x ∈ X, ((ρ.rationalMatrix x).val * A).trace = ((ρ.rationalMatrix x).val * Q).trace := by
    have hsub : (Q - A).vec ∈ vanish ρ X := by rwa [vec_sub, ← he, add_sub_cancel_right]
    intro x hx
    have hz := (vec_mem ρ X _).mp hsub x hx
    rw [mul_sub, trace_sub, sub_eq_zero] at hz
    exact hz.symm
  refine ⟨A, ?_, hA⟩
  intro g
  have hin : (translate α ρ g A - A).vec ∈ vanish ρ X := by
    rw [vec_mem]
    intro x hx
    rw [mul_sub, trace_sub, translate_trace, hA _ (hX g x hx), hA _ hx, hQ g x hx, sub_self]
  have hw' : (translate α ρ g A - A).vec ∈ W := by
    rw [vec_sub, ← action_vec]
    exact W.sub_mem (hW.rationalMatrix_mulVec_mem g hw) hw
  have hfix := sub_eq_zero.mp (vec_eq_zero_iff.mp
    (Submodule.disjoint_def.mp hcompl.disjoint _ hin hw'))
  have e := congrArg (· * (ρ.rationalMatrix g).val) hfix.symm
  rwa [translate, mul_assoc _ (ρ.rationalMatrix g⁻¹).val, ← Units.val_mul,
    ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_one] at e

include hG in
/-- Prescribed values at an arbitrary family of representatives, provided
one matrix coefficient takes these values on their full orbits. -/
theorem exists_trace_on {I : Type*} (x : I → rationalPoints G) (c : I → F)
    (Q : Matrix (Fin n) (Fin n) F)
    (hQ : ∀ i g, ((ρ.rationalMatrix ((rationalTwist α).conj g (x i))).val * Q).trace = c i) :
    ∃ T : TwistedTrace α, ∀ i, T.value (x i) = c i := by
  let U := {z | ∃ i g, (rationalTwist α).conj g (x i) = z}
  have hU : ∀ g z, z ∈ U → (rationalTwist α).conj g z ∈ U := by
    rintro g _ ⟨i, a, rfl⟩
    exact ⟨i, a * g, TwistedSpace.conj_mul _ _ _ _⟩
  obtain ⟨A, hA, he⟩ := exists_intertwiner α ρ hG U hU Q (by
    rintro g _ ⟨i, a, rfl⟩
    rw [← TwistedSpace.conj_mul, hQ, hQ])
  refine ⟨⟨n, ρ, A, hA⟩, fun i => ?_⟩
  have hi : (rationalTwist α).conj 1 (x i) = x i := by
    change (1 : rationalPoints G)⁻¹ * x i * rationalPoints.mapEquiv α 1 = _
    rw [inv_one, one_mul, map_one, mul_one]
  exact (he _ ⟨i, 1, hi⟩).trans (by simpa only [hi] using hQ i 1)

end Langlands.Endoscopy.GeometricTransfer.TwistedTrace
