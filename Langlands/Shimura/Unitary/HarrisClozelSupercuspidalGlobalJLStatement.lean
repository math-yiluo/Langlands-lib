import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement

/-! # Global Jacquet–Langlands with supercuspidal components at the division places -/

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
private local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance (S : OperatorRealization F n) : AddCommGroup S.Space := Submodule.addCommGroup _
private local instance {p : Langlands.Global.FinitePlace F} (π : LocalRealization F n p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
/-- The existence part of Clozel's global transfer for the Harris division datum, with
square-integrable and supercuspidal source components at both division places. -/
def HarrisClozelSupercuspidalGlobalJLStatement : Prop :=
  ∀ (E₀ E A : Type) [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
    [Field E] [NumberField E] [IsTotallyComplex E] [IsCMField E]
    [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E] [CompactSpace (AdeleQuotient E)]
    [Ring A] [Algebra E A] [Algebra E₀ A] [IsScalarTower E₀ E A]
    (r : ℕ) (D : CentralSimpleUnitaryData E₀ E A (r + 1))
    (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (v : Langlands.Global.FinitePlace E)
    (χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b),
    letI : FiniteDimensional E A := D.finite
    let G := divisionGroup (E := E) (A := A)
    let w := Langlands.Global.Harris.conjPlace E v
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G),
      CuspidalPairPoles.IsTrivialOnSplitCentre S →
      v ≠ w → D.IsDivision →
      IsDivisionAt E A v → IsDivisionAt E A w →
      (∀ p : Langlands.Global.FinitePlace E, p ≠ v → p ≠ w → IsSplitAt E A p (r + 1)) →
      (∀ p : Langlands.Global.FinitePlace E,
        (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible) →
      (P.localComponent v).IsSquareIntegrable → (P.localComponent w).IsSquareIntegrable →
      (P.localComponent v).IsSupercuspidal → (P.localComponent w).IsSupercuspidal →
      ∃ T : Subrepresentation (canonicalL2RightAction E G hCST hG),
        IsClosedIrreducible T ∧
        (∀ p : Langlands.Global.FinitePlace E,
          let πp := P.localComponent p
          ∃ (Y : ModuleCat ℂ) (τp : Representation ℂ (PlaceGroupPoints E G (.inr p)) Y),
            τp.IsIrreducible ∧ IsAdmissible τp ∧
            (∃ f : τp.IntertwiningMap
                (T.toRepresentation.comp (AdelicGroupPoints.ofPlace E G (.inr p))),
              Function.Injective f) ∧
            ((p = v ∨ p = w) → IsDivisionLocalTransfer (A := A) p
              (ModuleCat.of ℂ πp.Space) πp.representation Y τp) ∧
            (p ≠ v → p ≠ w → IsSplitLocalTransfer (A := A) p
              (ModuleCat.of ℂ πp.Space) πp.representation Y τp)) ∧
        IsInfiniteTransfer (A := A)
          (OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb).action T.toRepresentation

end Langlands.Shimura.HarrisClozel
