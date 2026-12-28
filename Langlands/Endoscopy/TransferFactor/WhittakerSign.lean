import Langlands.Endoscopy.TransferFactor.WhittakerArtin
import Langlands.LocalFactor.DeligneHenniartWitnessAlgebra

/-! # The square of the local constant in the Whittaker normalization -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Langlands.Endoscopy.TransferFactor.Whittaker

open GroupScheme LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.NonabelianSystem.DeligneHenniart

universe u

/-- Kottwitz–Shelstad (1999), §5.3, p. 65, and (2012), §5.5. The common scalar for the
two Whittaker normalizations has square `det V(-1)`, which is a sign. -/
def EpsilonSignStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B : PadicField.{u} p) (e : ReciprocityFamily B)
    (ε : NonabelianSystem.Assignment.{u,u} B) (hε : NonabelianSystem.IsSystem B e ε)
    (E : Extension B) (ψ : AdditiveCharacter B E) (μ : SelfDualMeasure B E ψ)
    (K : Type u) [Field K] [Algebra E.field K] [IsSepClosure E.field K]
    (q : weilSubgroup B E →* (K ≃ₐ[E.field] K)) (hq : Continuous q)
    (G H : GroupScheme (Spec (CommRingCat.of E.field))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (dG : GaloisPinningData E.field K G) (dH : GaloisPinningData E.field K H),
    let δ := fieldDeterminant B e E (virtualClass q hq dG dH) (-1)
    epsilon B e ε hε E ψ μ q hq dG dH ^ 2 = δ ∧ (δ = 1 ∨ δ = -1)

end Langlands.Endoscopy.TransferFactor.Whittaker
