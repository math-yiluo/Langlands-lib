import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # Strong multiplicity one for the discrete spectrum of `GL_n`

Strong multiplicity one for the discrete spectrum of `GL_{r+1}` over a number field (Mœglin and
Waldspurger 1989, with Jacquet and Shalika 1981, Theorem 4.4; as recalled in Badulescu 2008, §4.4,
point (b)), in the form used for the canonical `L²([G])` of the Library: two closed irreducible
summands of canonical `L²([GL_{r+1}])` whose finite local constituents agree at almost all finite
places are isometrically equivalent. It has the same shape as
`DivisionStrongMultiplicityOneStatement`, with the unit group scheme of a division algebra
replaced by the group scheme `GL_{r+1}`. The paired Markdown states the sources and the
derivation. The module states the proposition and contains no proof. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

private local instance generalLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance generalLinearLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- **Strong multiplicity one for the discrete spectrum of `GL_{r+1}`** (Mœglin–Waldspurger 1989
and Jacquet–Shalika 1981, Theorem 4.4; Badulescu 2008, §4.4). Let `F` be a number field and
`G = GL_{r+1}` over `F` (`GroupScheme.GeneralLinear.groupScheme`). Let `T` and `T'` be closed
irreducible summands of the canonical `L²([G]) = L²(A_G G(F) \ G(𝔸_F))` with its right regular
representation. Suppose that outside a finite set of finite places `p`, some finite constituent
of `T` at `p` (`IsFiniteConstituent`) is isomorphic to some finite constituent of `T'` at `p`.
Then a linear isometric equivalence `T ≃ T'` intertwines the actions of `G(𝔸_F)`. -/
def GeneralLinearDiscreteStrongMultiplicityOneStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ),
    let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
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
