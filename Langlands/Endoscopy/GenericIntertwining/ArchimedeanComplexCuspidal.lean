import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFormGradings
import Langlands.Representation.RealReductive.ComplexCuspidalMinimal

/-! # Cuspidality for the complex bilinear matrix models -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A monomial form with trivial field involution gives complex-linear Lie equations. -/
theorem FormLie.isMinimal_of_complex {N : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G}
    (F : FormLie R) (hσ : F.σ = AlgEquiv.refl) (P : ParabolicPair R) (hc : P.IsCuspidal) :
    P.IsMinimal := by
  apply P.isMinimal_of_complex_isCuspidal _ _ hc
  · intro X hX
    rw [F.mem] at hX ⊢
    intro i j
    have he := hX i j
    rw [hσ] at he ⊢
    change X (F.p j) (F.p i) * (F.c j : ℂ) + (F.c i : ℂ) * X i j = 0 at he
    change (Complex.I • X (F.p j) (F.p i)) * (F.c j : ℂ) +
      (F.c i : ℂ) * (Complex.I • X i j) = 0
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, he, smul_zero]
  · intro X
    rw [F.dagger]
    change (Complex.I • X)ᴴ = -(Complex.I • Xᴴ)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]

theorem even_isMinimal_of_isCuspidal (m : ℕ) (P : ParabolicPair (specialComplex m))
    (hc : P.IsCuspidal) : P.IsMinimal :=
  (specialLie m true ℂ (isPositive_ofStar_complexMatrix _)).isMinimal_of_complex rfl P hc

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
