import Langlands.BaseChange.Unitary.UnramifiedSimilitude
import Langlands.BaseChange.Unitary.IntegralBlockOrbit

/-! # The matrix embedding for a family of coefficient orbits -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe t r u v

namespace Langlands.BaseChange.Unitary

open Shimura MatrixPattern AdjointPattern

namespace IntegralBlockOrbit

variable {A : Type t} [CommRing A] {n : ℕ} (D : IntegralBlockOrbit A n)
  (K : Type t) [CommRing K] [Algebra A K]

abbrev scalarRing := D.R ⊗[A] K
abbrev entryRing (w : D.W) := D.scalarRing K ⊗[D.R] D.E w
abbrev matrixAlgebra := (blocks D.shape D.reverse).algebra (D.scalarRing K) (D.entryRing K)
abbrev matrixAdjoint := (blocks D.shape D.reverse).adjoint (R := D.scalarRing K) (E := D.entryRing K)
  (baseChangePartnerConj D.bar D.c (D.scalarRing K))
  (baseChangePartnerConj_involutive D.bar D.c D.involutive (D.scalarRing K))

end IntegralBlockOrbit

variable {A : Type t} [CommRing A] {n : ℕ} {I : Type t}
  (D : I → IntegralBlockOrbit A n) (K : Type t) [CommRing K] [Algebra A K]
  {S : Type r} [CommRing S] [TopologicalSpace S] (C : SimilitudeModel.{u,v} S n)

/-- The coefficient comparisons needed to assemble the block algebras. -/
structure OrbitCoordinates where
  index : (Σ i, (D i).W) ≃ C.unitary.W
  scalar : (∀ i, (D i).scalarRing K) ≃+* S
  entry : ∀ i w, (D i).entryRing K w ≃+* C.unitary.B (index ⟨i,w⟩)
  scalar_entry : ∀ (t : ∀ i, (D i).scalarRing K) i w,
    entry i w (t i ⊗ₜ[(D i).R] (1 : (D i).E w)) = C.scalar (scalar t) (index ⟨i,w⟩)
  conj_entry : ∀ (x : C.M) i w,
    entry i w (baseChangePartnerConj (D i).bar (D i).c ((D i).scalarRing K) w
      ((entry i ((D i).bar w)).symm (x (index ⟨i,(D i).bar w⟩)))) =
        C.unitary.coefficientConjugation x (index ⟨i,w⟩)

namespace OrbitCoordinates

variable {D K C} (X : OrbitCoordinates D K C)

/-- Insert all the supported matrices in the original matrix algebra. -/
def matrix : (∀ i, (D i).matrixAlgebra K) →+* C.unitary.R :=
  (RingEquiv.piCongrLeft (fun j => Matrix (Fin n) (Fin n) (C.unitary.B j)) X.index).toRingHom.comp
    (RingHom.pi fun j : Σ i, (D i).W => (X.entry j.1 j.2).mapMatrix.toRingHom.comp
      ((Pi.evalRingHom _ j.2).comp (((D j.1).matrixAlgebra K).val.toRingHom.comp
        (Pi.evalRingHom (fun i => ↥((D i).matrixAlgebra K)) j.1))))

theorem matrix_entry (x : ∀ i, (D i).matrixAlgebra K) (i : I) (w : (D i).W) (a b : Fin n) :
    X.matrix x (X.index ⟨i,w⟩) a b = X.entry i w ((x i).val w a b) := by
  let e := RingEquiv.piCongrLeft (fun j => Matrix (Fin n) (Fin n) (C.unitary.B j)) X.index
  let y := fun j : Σ i, (D i).W => (X.entry j.1 j.2).mapMatrix ((x j.1).val j.2)
  exact congrArg (fun z => z ⟨i,w⟩ a b) (e.symm_apply_apply y)

theorem matrix_injective : Function.Injective X.matrix := by
  intro x y h
  funext i
  apply Subtype.ext
  funext w
  apply Matrix.ext
  intro a b
  apply (X.entry i w).injective
  rw [← X.matrix_entry, ← X.matrix_entry,h]

theorem matrix_scalar (t : ∀ i, (D i).scalarRing K) :
    X.matrix (fun i => algebraMap ((D i).scalarRing K) ((D i).matrixAlgebra K) (t i)) =
      algebraMap S C.unitary.R (X.scalar t) := by
  funext j
  obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
  apply Matrix.ext
  intro a b
  change X.matrix _ _ a b = C.scalarMatrix (X.scalar t) _ a b
  rw [matrix_entry,C.scalarMatrix_apply]
  change X.entry i w (Matrix.scalar (Fin n) (t i ⊗ₜ[(D i).R] (1 : (D i).E w)) a b) = _
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · exact X.scalar_entry t i w
  · exact map_zero _

theorem matrix_range (m : C.unitary.R) : m ∈ Set.range X.matrix ↔
    ∀ i w a b, ¬ ((D i).shape w).sameBlock a b → m (X.index ⟨i,w⟩) a b = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ i w a b hab
    rw [matrix_entry]
    rw [(x i).property w (Set.mem_univ w) a b hab,map_zero]
  · intro hm
    let m' := fun i w => (X.entry i w).symm.mapMatrix (m (X.index ⟨i,w⟩))
    have hx (i : I) : m' i ∈ (D i).matrixAlgebra K := by
      intro w _ a b hab
      change (X.entry i w).symm (m (X.index ⟨i,w⟩) a b) = 0
      rw [hm i w a b hab,map_zero]
    refine ⟨fun i => ⟨m' i,hx i⟩,?_⟩
    funext j
    obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
    apply Matrix.ext
    intro a b
    rw [matrix_entry]
    exact (X.entry i w).apply_symm_apply _

end OrbitCoordinates
end Langlands.BaseChange.Unitary
