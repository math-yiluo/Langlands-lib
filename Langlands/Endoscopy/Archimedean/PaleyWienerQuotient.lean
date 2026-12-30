import Langlands.Endoscopy.Archimedean.LiftTwist
import Langlands.Endoscopy.Archimedean.WeylTruncation
import Langlands.Endoscopy.GeometricTransfer.ArchStages
import Langlands.Stabilization.Local.WeightedReal.PaleyWienerAssembly

/-! # Imaginary trace data on orbital quotients -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.PW.Levi

open GeometricTransfer
open Langlands.Stabilization.Local.WeightedReal (AxisPoint)

universe l i w t o x b

variable {L : Type l} {I : L → Type i} (P : ∀ a, Data (I a))

/-- Restriction of a Weyl invariant family to imaginary parameters. -/
def axisValues {W : Type w} [Group W] (ρ : W →* (Families P ≃L[ℂ] Families P)) :
    fixed P ρ →ₗ[ℂ] (AxisPoint P → ℂ) where
  toFun f x := (P x.1).read (f.val x.1) x.2.1 x.2.2.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For scalar traces on unitary twists, exact kernel and image already
characterize the Paley–Wiener homeomorphism on the orbital quotient. -/
def QuotientCriterionStatement : Prop :=
  ∀ {L : Type l} [Finite L] {I : L → Type i} (P : ∀ a, Data (I a))
    {W : Type w} [Group W] [Finite W] (ρ : W →* (Families P ≃L[ℂ] Families P))
    (A : ArchOrbital.{t,o,x}) [Module ℝ A.tests.Test] [IsScalarTower ℝ ℂ A.tests.Test]
    [LocallyConvexSpace ℝ A.tests.Test] (B : ArchOrbital.TestStages.{t,o,x,b} A)
    [∀ n, ContinuousSMul ℂ (B.E n)], (∀ a, B.FinalTo (P a).Space) →
    ∀ D : A.tests.Test →ₗ[ℂ] (AxisPoint P → ℂ),
    (∀ n x, Continuous (fun f => D (B.map n f) x)) →
    ((∃! Φ : A.Q ≃L[ℂ] fixed P ρ, ∀ f, axisValues P ρ (Φ (A.proj f)) = D f) ↔
      LinearMap.ker D = A.tests.kernel ∧ LinearMap.range D = LinearMap.range (axisValues P ρ))

end Langlands.Endoscopy.Archimedean.PW.Levi
