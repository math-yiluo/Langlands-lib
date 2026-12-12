import Langlands.Representation.RealReductive.LefschetzFunctionCenterFixedStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionStatement

/-! # Lefschetz traces in complex matrix coordinates -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace MeasureTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false

universe w w₂

/-- The Casimir construction gives the geometric and trace clauses of the twisted
Euler–Poincaré function on the complex general linear group. -/
def ComplexLefschetzTraceStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)), (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
    InvolutionInvariantCasimirFormStatement R →
    KFiniteMultiplierStatement.{0, 0, w} R →
    TwistedEulerPoincarePrincipleStatement.{0, 0, w, w₂} R →
  ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ (F : HilbertRepresentation.{0, w₂} (ComplexGroup n)), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space),
    (∀ g : ComplexGroup n, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ (θFK : harishChandraSpace R F.toFrechet →ₗ[ℂ] harishChandraSpace R F.toFrechet),
    (∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space)) →
  ∀ (μG : Measure (ComplexGroup n)), μG.IsHaarMeasure →
  ∀ W ∈ nhdsSet ((compactInvolution n).unitary : Set (ComplexGroup n)),
  ∃ φ : ComplexGroup n → ℂ,
    IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ ∧
    IsBiFinite (compactInvolution n).unitary φ ∧ tsupport φ ⊆ W ∧
    (∀ (V : HilbertRepresentation.{0, w} (ComplexGroup n)),
      IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
        (h : IsHarishChandraModuleOf R V.toFrechet ρK dρ),
        (GKModule.ofRepresentation V.toFrechet ρK dρ h).HasFiniteLength →
      ∀ (I : V.Space →L[ℂ] V.Space),
        (∀ g : ComplexGroup n, I ∘L V.action g = V.action (σ.inverseUnits g) ∘L I) →
        I ∘L I = ContinuousLinearMap.id ℂ V.Space →
      ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
        (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
      ∃ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e ∧
        HasTrace V.action μG φ I e)

end Langlands.RealReductive
