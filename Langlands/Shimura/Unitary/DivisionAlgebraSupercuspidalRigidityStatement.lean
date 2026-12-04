import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalTransferRelations

/-! # Rigidity for the supercuspidal division class -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

/-- **Rigidity.** In the setting of `DivisionAlgebraSupercuspidalMultiplicityOneStatement`,
two closed irreducible summands `T`, `T'` of the canonical quotient `L²` of the unit group of
`A`, both with a component at `v₀` that is the local Jacquet–Langlands partner of a
supercuspidal representation, are equal if at every finite place outside a finite set they
have a common irreducible admissible constituent. -/
def DivisionAlgebraSupercuspidalRigidityStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    (r : ℕ), Algebra.IsCentral F A → (∀ a : A, a ≠ 0 → IsUnit a) →
    Module.finrank F A = (r + 1) ^ 2 →
    ∀ v₀ v₁ : Langlands.Global.FinitePlace F, IsTwoPlaceDivisionDatum A r v₀ v₁ →
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0})
      (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))
      (T T' : Subrepresentation
        (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)),
      IsClosedIrreducible T → IsSupercuspidalDivisionSummand A r v₀ T →
      IsClosedIrreducible T' → IsSupercuspidalDivisionSummand A r v₀ T' →
      (∃ bad : Finset (Langlands.Global.FinitePlace F),
        ∀ p : Langlands.Global.FinitePlace F, p ∉ bad →
          ∃ (X : ModuleCat.{0} ℂ)
            (τ : Representation ℂ
              (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p)) X),
            IsFiniteConstituent T.toRepresentation p X τ ∧
              IsFiniteConstituent T'.toRepresentation p X τ) →
      T = T'

end Langlands.Shimura.HarrisClozel
