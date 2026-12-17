import Langlands.Endoscopy.Parameter.LClassOperations
import Langlands.Endoscopy.Parameter.LocalWeilDeligne
import Langlands.Correspondence.OperationCompatibility

/-! # Operation compatibility for the geometric local Weil–Deligne map -/

namespace Langlands.Endoscopy.Parameter
open LocalKind Weil.Local Correspondence WeilDeligneRepresentation
universe u v

/-- Compatibility with the ordinary dual, character lines, scalar twists,
determinant and tensor product, in independent field and carrier universes. -/
def LocalWDOperationsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p),
    (∀ (n : ℕ+) (X : LClass nonarchimedean (localWeilGroup F) n),
      ParameterRelations.IsDualOf (localWDClass.{u,v} F n X)
        (localWDClass F n (dualLClass X))) ∧
    (∀ (χ : localWeilGroup F →ₜ* ℂˣ),
      IsRankOneParameterCharacter F χ.toMonoidHom
        (localWDClass.{u,v} F 1 (characterLClass χ))) ∧
    (∀ (n : ℕ+) (χ : localWeilGroup F →ₜ* ℂˣ) (X : LClass nonarchimedean (localWeilGroup F) n),
      ParameterRelations.IsTwistOf χ.toMonoidHom (localWDClass.{u,v} F n X)
        (localWDClass F n (twistLClass χ X))) ∧
    (∀ (n : ℕ+) (X : LClass nonarchimedean (localWeilGroup F) n),
      parameterDeterminant F (localWDClass.{u,v} F n X) = determinantLClass X) ∧
    (∀ (m n : ℕ+) (X : LClass nonarchimedean (localWeilGroup F) m)
        (Y : LClass nonarchimedean (localWeilGroup F) n),
      parameterForget F (localWDClass.{u,v} F (m*n) (tensorLClass X Y)) =
        tensorClass (parameterForget F (localWDClass.{u,v} F m X))
          (parameterForget F (localWDClass.{u,v} F n Y)))

end Langlands.Endoscopy.Parameter
