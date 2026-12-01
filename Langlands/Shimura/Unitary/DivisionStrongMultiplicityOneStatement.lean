import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement

/-! # Strong multiplicity one for the unit group of a division algebra

Badulescu 2008, Theorem 5.1(c), for the unit group `G' = Aˣ` of a central division algebra
`A` over a totally complex number field, in the form of an isometric equivalence of
irreducible summands of the Library's canonical `L²([G'])`. The paired Markdown states the
source and the derivation. The module states the proposition and contains no proof. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

/-- **Strong multiplicity one for the division group** (Badulescu 2008, Theorem 5.1(c), with
the factorization of a discrete series into its local components). Let `F` be a totally
complex number field and `A` a nonzero finite-dimensional central `F`-algebra in which every
nonzero element is a unit (a central division algebra over `F`), with unit group scheme
`G = divisionGroup`. Let `T` and `T'` be closed
irreducible summands of the canonical `L²([G]) = L²(A_G G(F) \ G(𝔸_F))` with its right regular
representation. Suppose that outside a finite set of finite places `p`, some finite constituent
of `T` at `p` (`IsFiniteConstituent`) is isomorphic to some finite constituent of `T'` at `p`.
Then a linear isometric equivalence `T ≃ T'` intertwines the actions of `G(𝔸_F)`. -/
def DivisionStrongMultiplicityOneStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [IsTotallyComplex F]
    [Ring A] [Nontrivial A] [Algebra F A] [FiniteDimensional F A],
    Algebra.IsCentral F A → (∀ a : A, a ≠ 0 → IsUnit a) →
    let G := divisionGroup (E := F) (A := A)
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)
      (T T' : Subrepresentation (canonicalL2RightAction F G hCST hG)),
      IsClosedIrreducible T → IsClosedIrreducible T' →
      (∃ bad : Finset (Langlands.Global.FinitePlace F),
        ∀ p : Langlands.Global.FinitePlace F, p ∉ bad →
          ∃ (X X' : ModuleCat.{0} ℂ)
            (τ : Representation ℂ (PlaceGroupPoints F G (.inr p)) X)
            (τ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) X'),
            IsFiniteConstituent T.toRepresentation p X τ ∧
            IsFiniteConstituent T'.toRepresentation p X' τ' ∧
            Nonempty (Representation.Equiv τ τ')) →
      ∃ e : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry e

end Langlands.Shimura.HarrisClozel
