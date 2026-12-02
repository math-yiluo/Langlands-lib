import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement

/-! # Uniqueness from all local constituents for a division group -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

/-- Two closed irreducible summands of the canonical quotient `L²` for the unit group of a
central division algebra over a totally complex number field are isometrically equivalent if
they have a common irreducible admissible constituent at every finite place and a common
irreducible Hilbert constituent at infinity. -/
def DivisionAllPlacesUniquenessStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [IsTotallyComplex F]
    [Ring A] [Nontrivial A] [Algebra F A] [FiniteDimensional F A],
    Algebra.IsCentral F A → (∀ a : A, a ≠ 0 → IsUnit a) →
    let G := divisionGroup (E := F) (A := A)
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)
      (T T' : Subrepresentation (canonicalL2RightAction F G hCST hG)),
      IsClosedIrreducible T → IsClosedIrreducible T' →
      (∀ p : Langlands.Global.FinitePlace F,
        ∃ (X : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints F G (.inr p)) X),
          IsFiniteConstituent T.toRepresentation p X τ ∧
          IsFiniteConstituent T'.toRepresentation p X τ) →
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℂ H) (_ : CompleteSpace H)
        (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H),
        IsClosedIrreducible (⊤ : Subrepresentation σ) ∧
        ∃ f : σ.IntertwiningMap
              (T.toRepresentation.comp (AdelicGroupPoints.ofInfinite F G).toMonoidHom),
        ∃ f' : σ.IntertwiningMap
              (T'.toRepresentation.comp (AdelicGroupPoints.ofInfinite F G).toMonoidHom),
          Isometry f ∧ Isometry f') →
      ∃ e : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry e

end Langlands.Shimura.HarrisClozel
