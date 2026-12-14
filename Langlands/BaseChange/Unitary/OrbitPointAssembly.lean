import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.BaseChange.Unitary.OrbitMatrixEmbedding
import Langlands.BaseChange.Unitary.IntegralBlockOrbitMatrix
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent
import Langlands.BaseChange.Unitary.SimilitudeChartTorus
import Langlands.Shimura.Unitary.SimilitudeAssembly

/-! # Group points assembled from the individual restricted orbits -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe t r u v

namespace Langlands.BaseChange.Unitary.OrbitCoordinates

open Shimura IntegralBlockProduct

variable {A : Type t} [CommRing A] {n : ℕ} {I : Type t} [Finite I]
  {D : I → IntegralBlockOrbit A n} {K : Type t} [CommRing K] [Algebra A K]
  {S : Type r} [CommRing S] [TopologicalSpace S] {C : SimilitudeModel.{u,v} S n}
  (X : OrbitCoordinates D K C)

omit [Finite I] in
theorem matrix_adjoint (x : ∀ i, (D i).matrixAlgebra K) :
    X.matrix (fun i => (D i).matrixAdjoint K (x i)) = C.adjoint (X.matrix x) := by
  funext j
  obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
  apply Matrix.ext
  intro a b
  rw [matrix_entry,C.adjoint_entry]
  have h := X.conj_entry (fun l => X.matrix x l b.rev a.rev) i w
  rw [matrix_entry, RingEquiv.symm_apply_apply] at h
  exact h

/-- The factorwise group identification in the tensor coordinates. -/
def factors (D : I → IntegralBlockOrbit A n) (K : Type t) [CommRing K] [Algebra A K] :
    (Over.mk (Spec.algebraMap A K) ⟶ (ambient D).X) ≃*
    (∀ i, ((D i).matrixAdjoint K).similitudes) :=
  (points D _).trans (MulEquiv.piCongrRight fun i => (D i).matrixEquiv K)

/-- The homomorphism to the original similitude group. -/
def hom : (Over.mk (Spec.algebraMap A K) ⟶ (ambient D).X) →* C.G :=
  (AlgebraInvolution.assemble (fun i => (D i).matrixAdjoint K) C.adjoint X.matrix X.scalar
    X.matrix_adjoint X.matrix_scalar).comp (factors D K).toMonoidHom

theorem hom_injective : Function.Injective X.hom :=
  (AlgebraInvolution.assemble_injective (fun i => (D i).matrixAdjoint K) C.adjoint X.matrix X.scalar X.matrix_adjoint X.matrix_scalar
    X.matrix_injective).comp (factors D K).injective

theorem mem_range (g : C.G) : g ∈ X.hom.range ↔
    ∀ i w a b, ¬ ((D i).shape w).sameBlock a b → (C.matrixUnit g).val (X.index ⟨i,w⟩) a b = 0 := by
  refine Iff.trans ?_ ((AlgebraInvolution.mem_range_assemble (fun i => (D i).matrixAdjoint K)
    C.adjoint X.matrix X.scalar X.matrix_adjoint X.matrix_scalar X.matrix_injective g).trans
      (X.matrix_range _))
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨factors D K x,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (factors D K).surjective y
    exact ⟨x,rfl⟩

theorem range_levi (P : StandardLeviShape C.unitary)
    (h : ∀ i w, (D i).shape w = P.blocks (X.index ⟨i,w⟩)) : X.hom.range = C.standardLevi P := by
  ext g
  rw [mem_range,C.mem_standardLevi_iff_offBlock_eq_zero]
  simp only [h]
  constructor
  · intro hm j
    obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
    exact hm i w
  · exact fun hm i w => hm _

variable (x : Over.mk (Spec.algebraMap A K) ⟶ (ambient D).X)

theorem hom_entry (i : I) (w : (D i).W) (a b : Fin n) :
    (C.matrixUnit (X.hom x)).val (X.index ⟨i,w⟩) a b =
      X.entry i w ((factors D K x i).val.1.val.val w a b) :=
  X.matrix_entry (fun j => (factors D K x j).val.1.val) i w a b

theorem hom_scalar : (C.multiplier (X.hom x)).val =
    X.scalar (fun i => (factors D K x i).val.2.val) := rfl

theorem hom_torus : X.hom x ∈ C.T ↔
    ∀ i w a b, a ≠ b → (factors D K x i).val.1.val.val w a b = 0 := by
  rw [C.mem_T_iff]
  constructor
  · intro h i w a b hab
    apply (X.entry i w).injective
    rw [← hom_entry,map_zero]
    exact congrFun (h hab) _
  · intro h a b hab
    funext j
    obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
    rw [SimilitudeModel.linearMatrix_apply,hom_entry,h i w a b hab,map_zero]
    rfl

theorem hom_borel : X.hom x ∈ C.B ↔
    ∀ i w a b, b < a → (factors D K x i).val.1.val.val w a b = 0 := by
  change (∀ a b, b < a → C.linearMatrix (X.hom x) a b = 0) ↔ _
  constructor
  · intro h i w a b hab
    apply (X.entry i w).injective
    rw [← hom_entry,map_zero]
    exact congrFun (h a b hab) _
  · intro h a b hab
    funext j
    obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
    rw [SimilitudeModel.linearMatrix_apply,hom_entry,h i w a b hab,map_zero]
    rfl

theorem hom_radical [NeZero n] : X.hom x ∈ C.N ↔ ∀ i,
    (∀ w a b, b < a → (factors D K x i).val.1.val.val w a b = 0) ∧
    (factors D K x i).val.2 = 1 ∧ ∀ w a, (factors D K x i).val.1.val.val w a a = 1 := by
  constructor
  · intro h i
    refine ⟨(X.hom_borel x).mp h.1 i, Units.ext ?_, ?_⟩
    · have he := congrArg Units.val (C.multiplier_eq_one_of_mem_N h)
      rw [hom_scalar, Units.val_one, ← map_one X.scalar] at he
      exact congrFun (X.scalar.injective he) i
    · intro w a
      apply (X.entry i w).injective
      rw [← hom_entry, map_one]
      exact congrFun (h.2 a) _
  · intro h
    refine ⟨(X.hom_borel x).mpr (fun i => (h i).1),?_⟩
    intro a
    funext j
    obtain ⟨⟨i,w⟩,rfl⟩ := X.index.surjective j
    change (C.matrixUnit (X.hom x)).val _ a a = 1
    rw [hom_entry,(h i).2.2 w a,map_one]

end Langlands.BaseChange.Unitary.OrbitCoordinates
