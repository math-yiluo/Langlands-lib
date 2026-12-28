import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.GroupScheme.JordanComponents.ClosedLift

/-! # Central coordinates for an ordinary auxiliary group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme SimultaneousTransfer
universe u

/-- Trace projection onto the span of the central torus in a representation.
On rational points it is invariant on geometric conjugacy classes and
equivariant for central translation. -/
def AuxiliaryTraceStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    {θ : H ≅ H} (E : Auxiliary θ (Iso.refl J)) {n : ℕ}
    (ρ : MatrixRepresentation J (Fin n)),
    let A := Matrix (Fin n) (Fin n) F
    let r : rationalPoints J → A := fun x => (ρ.rationalMatrix x).val
    let Z := Submodule.span F (Set.range (fun c => r (E.includeCenter c)))
    ∃ P : A →ₗ[F] A, (∀ a, P a ∈ Z) ∧ (∀ a ∈ Z, P a = a) ∧ P 1 = 1 ∧
      (∀ a, ∀ b ∈ Z, Matrix.trace (P a * b) = Matrix.trace (a * b)) ∧
      (∀ c a, P (r (E.includeCenter c) * a) = r (E.includeCenter c) * P a) ∧
      ∀ x y, geometricConjugate (Iso.refl J) x y → P (r x) = P (r y)

end Langlands.Endoscopy.Transfer.Exponential
