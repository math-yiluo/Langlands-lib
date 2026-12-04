import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalTransferRelations

/-! # Multiplicity one for the supercuspidal division class -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

/-- **Multiplicity one.** Let `A` be a central division algebra of dimension `(r + 1)²` over a
number field `F`, division at the distinct finite places `v₀`, `v₁` and split at every other
place. A closed irreducible summand `T` of the canonical quotient `L²` of the unit group of
`A` whose component at `v₀` is the local Jacquet–Langlands partner of a supercuspidal
representation occurs once: every closed irreducible summand `T'` with an isometric
equivariant linear equivalence `T ≃ T'` equals `T`. -/
def DivisionAlgebraSupercuspidalMultiplicityOneStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    (r : ℕ), Algebra.IsCentral F A → (∀ a : A, a ≠ 0 → IsUnit a) →
    Module.finrank F A = (r + 1) ^ 2 →
    ∀ v₀ v₁ : Langlands.Global.FinitePlace F, IsTwoPlaceDivisionDatum A r v₀ v₁ →
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0})
      (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))
      (T T' : Subrepresentation
        (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)),
      IsClosedIrreducible T → IsSupercuspidalDivisionSummand A r v₀ T →
      IsClosedIrreducible T' →
      (∃ e : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry e) →
      T = T'

end Langlands.Shimura.HarrisClozel
