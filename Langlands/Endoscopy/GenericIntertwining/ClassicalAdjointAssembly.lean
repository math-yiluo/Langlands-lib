import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointRoots
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointSemisimple

/-! # The adjoint parameter from a triangularization in the dual Levi subgroup -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open CentralBlocks LiftScalar ClassicalMatrix
open scoped Matrix Classical

namespace ClassicalAdjoint

section Read

variable {k : Kind} {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Matrices of a realization read in the coordinates conjugated by `h`. -/
def conjRead (R : M →ₗ[ℂ] Mat (size k n)) (h : GL (Fin (size k n)) ℂ) :
    M →ₗ[ℂ] Mat (size k n) where
  toFun x := (h⁻¹).val * R x * h.val
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by simp

theorem conjRead_apply (R : M →ₗ[ℂ] Mat (size k n)) (h : GL (Fin (size k n)) ℂ) (x : M) :
    conjRead R h x = (h⁻¹).val * R x * h.val := rfl

theorem conjRead_injective {R : M →ₗ[ℂ] Mat (size k n)} (hR : Function.Injective R)
    (h : GL (Fin (size k n)) ℂ) : Function.Injective (conjRead R h) := by
  intro x y e
  apply hR
  have e' := congrArg (fun Z => h.val * Z * (h⁻¹).val) e
  simpa [conjRead_apply, Matrix.mul_assoc] using e'

end Read

section Assembly

variable {k : Kind} {n : ℕ}

/-- Every element of the dual group that is block diagonal for the restricted
weights of `L` is conjugate to an upper triangular matrix by an element of the
dual group that is block diagonal for the restricted weights. -/
def Triangularizable (L : Levi k n) : Prop :=
  ∀ U : GL (Fin (size k n)) ℂ, U ∈ group k n →
    Blocks (fun a => restrict L (weight k n a)) false U.val →
    ∃ h : GL (Fin (size k n)) ℂ, h ∈ group k n ∧
      Blocks (fun a => restrict L (weight k n a)) false h.val ∧
      (h⁻¹ * U * h).val.IsUpperTriangular

variable {G : Type} [Group G] [TopologicalSpace G] {L : Levi k n} {t : Twist}
  {η : G →ₜ* ℂˣ}

/-- The classical matrix model of the adjoint representation of a parameter,
read in the coordinates conjugated by an element `h` of the dual Levi subgroup
that triangularizes the parameter at `w`. -/
def adjointModel (hL : L.Standard) (ht : t.Fits L) (hη : η ^ 2 = 1) (φ : Parameter L t η)
    (P : Path (Weight n)) (hP : P.P₁ ⊆ positiveWeights L) (w : G)
    {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val)
    (htri : (h⁻¹ * φ.toFun w * h).val.IsUpperTriangular) :
    Model L P w η (adjointRead hη ht φ) (weight k n)
      (torusOf (diagUnit htri)) where
  adjoint := adjointPair_adjoint hη ht φ
  diagram := adjointDiagram hη ht φ
  pinned β hβ := pinned_model (A := adjointPair hη ht φ) (adjointLiftEquiv hη ht φ) (adjointDiagram hη ht φ) ht
    (adjointDiagram_apply hη ht φ) hL (hP (Finset.mem_filter.mp hβ).2.1)
  read := conjRead (adjointRead hη ht φ) h
  injective := conjRead_injective (adjointPair_adjoint hη ht φ).injective h
  basis β hβ := by
    have hβ' := hP (Finset.mem_filter.mp hβ).2.1
    refine ⟨fibreBasis (A := adjointPair hη ht φ) (adjointLiftEquiv hη ht φ) hL hβ' hh hb,
      fun a i j hij => ?_⟩
    have hf := fibreBasis_apply (A := adjointPair hη ht φ) (adjointLiftEquiv hη ht φ) hL hβ' hh hb a
    have e : conjRead (adjointRead hη ht φ) h
        (fibreBasis (A := adjointPair hη ht φ) (adjointLiftEquiv hη ht φ) hL hβ' hh hb a).val =
        rootVec (leadOf a) := by
      rw [conjRead_apply, show adjointRead hη ht φ
          (fibreBasis (A := adjointPair hη ht φ) (adjointLiftEquiv hη ht φ) hL hβ' hh hb a).val =
          h.val * rootVec (leadOf a) * (h⁻¹).val from hf]
      simp [← Matrix.mul_assoc]
    rw [e] at hij
    rw [weight_sub_of_rootVec hij]
    exact (leadOf_spec a).2.1
  U := h⁻¹ * φ.toFun w * h
  triangular := htri
  diagonal := diagonal_torus (conj_mem_group hh (φ.dual w)) htri
  conjugation x := by
    rw [conjRead_apply, conjRead_apply, adjointRead_rep]
    simp only [adjoint, adjointDiagram_apply, mul_inv_rev, inv_inv, Units.val_mul,
      Matrix.mul_assoc]
    simp [← Matrix.mul_assoc]

theorem adjointModel_read (hL : L.Standard) (ht : t.Fits L) (hη : η ^ 2 = 1)
    (φ : Parameter L t η) (P : Path (Weight n)) (hP : P.P₁ ⊆ positiveWeights L) (w : G)
    {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val)
    (htri : (h⁻¹ * φ.toFun w * h).val.IsUpperTriangular) (x : adjointPair hη ht φ) :
    (adjointModel hL ht hη φ P hP w hh hb htri).read x =
      (h⁻¹).val * adjointRead hη ht φ x * h.val := rfl

end Assembly

/-- `ClassicalAdjointParameterStatement` holds as soon as the elements of the
dual group inside the dual Levi subgroup of every standard Levi can be
triangularized inside that subgroup. -/
theorem classicalAdjointParameter_of_triangularizable
    (H : ∀ {k : Kind} {n : ℕ} (L : Levi k n), L.Standard → Triangularizable L) :
    ClassicalAdjointParameterStatement := by
  intro G _ _ k n L hL t ht η hη φ P hP w
  obtain ⟨h, hh, hb, htri⟩ := H L hL (φ.toFun w) (φ.dual w) (φ.levi w)
  refine ⟨adjointLift hη ht φ, adjointLiftEquiv hη ht φ, adjointLiftEquiv_apply hη ht φ,
    adjointLift_semisimple hη ht φ, ?_⟩
  intro A R
  refine ⟨torusOf (diagUnit htri), adjointModel hL ht hη φ P hP w hh hb htri, h, hh, hb,
    adjointModel_read hL ht hη φ P hP w hh hb htri, rfl, adjointDiagram_apply hη ht φ,
    fun i hi htu => block_clause ht htu φ w hh hb htri i hi, ?_⟩
  intro i _ htu hw H' _ _ j hj u hu
  subst htu
  exact block_clause_unitary ht φ w hw hh hb htri i j hj u hu

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
