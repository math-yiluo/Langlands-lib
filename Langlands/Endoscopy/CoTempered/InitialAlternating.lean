import Langlands.Endoscopy.CoTempered.InitialMovement
import Langlands.Endoscopy.CoTempered.InitialUnitaryOnSupport

/-! # The rank-one alternating identity on supported families -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe w v a

/-- Given the table rules at zero, commutation and a nontrivial action on
isolated induced pairs suffice for the rank-one input. -/
def InitialAlternatingStatement : Prop :=
  ∀ {W : Type w} {U : Type a} (S : DerivativeSystem.{w,v} W) (j : S.Rep ↪ U)
    (a : Equiv.Perm U) (b : W) (F I : Module.End ℕ (U →₀ ℕ)),
    InitialSupported S j b F I → AubertDerivative a I I →
    (∀ t, InitialDiscrete S t → a (j t) = j t) →
    InitialMovement S j a b I → InitialRankOneOnSupport S j a b F I

end Langlands.Endoscopy.CoTempered
