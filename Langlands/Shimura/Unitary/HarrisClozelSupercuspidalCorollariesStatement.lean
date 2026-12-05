import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferStatement
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalMultiplicityOneStatement

/-! # The Harris–Clozel statements as cases of the simple global correspondence

`HarrisClozelSupercuspidalMultiplicityOneStatement` is multiplicity one, for the Harris division
datum, of a closed irreducible summand of the canonical quotient `L²` of the division group whose
constituent at `v` is the local Jacquet–Langlands partner of the supercuspidal component at `v`
of a cuspidal presentation; the summand produced by `HarrisClozelSupercuspidalGlobalJLStatement`
is of this kind. `HarrisClozelSupercuspidalCorollariesStatement` is the implication: the transfer
from `GL_{r+1}` (`DivisionAlgebraSupercuspidalGlobalTransferStatement`) and multiplicity one
(`DivisionAlgebraSupercuspidalMultiplicityOneStatement`) for central division algebras over
number fields imply `HarrisClozelSupercuspidalGlobalJLStatement` and
`HarrisClozelSupercuspidalMultiplicityOneStatement`. The module states these propositions and
contains no proof. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private local instance : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance {p : Langlands.Global.FinitePlace F} (π : LocalRealization F n p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
/-- **Multiplicity one for the Harris division datum.** For the Harris division datum `D` of
`HarrisClozelSupercuspidalGlobalJLStatement`, with `A` a division algebra at `v` and at its
conjugate `w` and split at every other finite place, and a cuspidal presentation `P` whose
component at `v` is supercuspidal: let `T` be a closed irreducible summand of the canonical
quotient `L²` of the unit group of `A` with a finite constituent at `v` that is a division local
transfer of the component of `P` at `v`. Every closed irreducible summand isometrically equivalent
to `T` is equal to `T`. -/
def HarrisClozelSupercuspidalMultiplicityOneStatement : Prop :=
  ∀ (E₀ E A : Type) [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
    [Field E] [NumberField E] [IsTotallyComplex E] [IsCMField E]
    [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E] [CompactSpace (AdeleQuotient E)]
    [Ring A] [Algebra E A] [Algebra E₀ A] [IsScalarTower E₀ E A]
    (r : ℕ) (D : CentralSimpleUnitaryData E₀ E A (r + 1))
    (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (v : Langlands.Global.FinitePlace E),
    letI : FiniteDimensional E A := D.finite
    let G := divisionGroup (E := E) (A := A)
    let w := Langlands.Global.Harris.conjPlace E v
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G),
      v ≠ w → D.IsDivision →
      IsDivisionAt E A v → IsDivisionAt E A w →
      (∀ p : Langlands.Global.FinitePlace E, p ≠ v → p ≠ w → IsSplitAt E A p (r + 1)) →
      (P.localComponent v).IsSupercuspidal →
      ∀ T T' : Subrepresentation (canonicalL2RightAction E G hCST hG),
        IsClosedIrreducible T →
        (∃ (Y : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints E G (.inr v)) Y),
          IsFiniteConstituent T.toRepresentation v Y τ ∧
            IsDivisionLocalTransfer (A := A) v (ModuleCat.of ℂ (P.localComponent v).Space)
              (P.localComponent v).representation Y τ) →
        IsClosedIrreducible T' →
        (∃ e : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry e) →
        T = T'

/-- **The Harris–Clozel statements from the simple global correspondence.** The transfer from
`GL_{r+1}` and multiplicity one for central division algebras with two division places imply the
global statement for the Harris division datum and its multiplicity one. -/
def HarrisClozelSupercuspidalCorollariesStatement : Prop :=
  DivisionAlgebraSupercuspidalGlobalTransferStatement →
    DivisionAlgebraSupercuspidalMultiplicityOneStatement →
      HarrisClozelSupercuspidalGlobalJLStatement ∧ HarrisClozelSupercuspidalMultiplicityOneStatement

end Langlands.Shimura.HarrisClozel
