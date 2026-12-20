import Langlands.VirtualRepresentation.ExactDeterminant
import Langlands.Endoscopy.GenericIntertwining.ExtensionLambda

/-! # The square and fourth power of the Langlands extension constant -/

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.NonabelianSystem VirtualRepresentation

universe u v

/-- The extension constant squared is the permutation determinant at a
reciprocity lift of `-1`. Its fourth power is trivial. -/
def LambdaPowersStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
    (E L : Extension F) (h : E.field ≤ L.field) (ψ : AdditiveCharacter F E)
    (μ : SelfDualMeasure F E ψ) (ν : SelfDualMeasure F L (traceCharacter F E L h ψ))
    (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
    extensionLambda F e ε hε E L h ψ μ ν ^ 2 =
      ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
        (induce F E L h (trivialLine.{u,v} F L)) w ∧
    extensionLambda F e ε hε E L h ψ μ ν ^ 4 = 1

end Langlands.Endoscopy.GenericIntertwining
