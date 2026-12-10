import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicOccurrenceReductionStatement
import Langlands.Automorphic.CuspidalWhittakerBandBound
import Langlands.Global.Arithmetic.HarrisConjugateSelfDualUnitaryCentralCharacterProof
import Langlands.GroupScheme.FiniteAlgebraUnitsSplitting
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Proof of the reduction of Clozel's transfer with the automorphic occurrence

See `HarrisClozelAutomorphicOccurrenceReduction.md`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic Langlands.GroupScheme
open Langlands.Shimura.FiniteUnitary (IsSplitAt)
open Langlands.Shimura.HarrisClozel (divisionGroup)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} (S : OperatorRealization F m) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
/-- The two-place supercuspidal global transfer, restricted involution stability, the
two facts on conjugate self-dual cuspidal classes, the two local facts on the datum, and the
supercuspidal automorphic similitude transfer imply `ClozelAutomorphicOccurrenceStatement`. -/
theorem clozelAutomorphicOccurrenceReduction :
    ClozelAutomorphicOccurrenceReductionStatement D C := by
  intro hJL hStability hPair hCentre hPlaces hMatrix hTransfer
    hCompact hDivision hSignature v₀ hSplit hDivisionAbove hQuasiSplit c w hw
    hRegular hSelfDual hSuper
  obtain ⟨S, P, hClass, hP, hSuperW, hSuperConj, hSquareW, hSquareConj⟩ :=
    hPair F r c w hSelfDual hSuper
  have hRegularS : S.isoClass.HasRegularHighestWeight := hClass.symm ▸ hRegular
  have hSelfDualS : S.isoClass.IsConjugateSelfDual := hClass.symm ▸ hSelfDual
  obtain ⟨χ, hχ, hSχ⟩ := Harris.conjugateSelfDualUnitaryCentralCharacter F r S hSelfDualS
  let b := OperatorDeterminantSlice.unitaryForm F (r + 1) S.realization (Nat.succ_ne_zero r)
    S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band F S)
  have hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner F (r + 1) S.realization (Nat.succ_ne_zero r)
      S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band F S)
  let adelicAlgebra : Algebra E (Adeles F) := Algebra.compHom (Adeles F) (algebraMap E F)
  let adelicTower : IsScalarTower E F (Adeles F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional F A := D.finite
  let : Algebra.IsCentral F A := D.central
  let : IsSimpleRing A := D.simple
  have hG : IsConnectedReductive (divisionGroup (E := F) (A := A)) :=
    FiniteAlgebraUnits.isConnectedReductive F A (Module.finBasis F A)
  have hCST := centralSplitTorusCharacter.{0}
  obtain ⟨hDistinct, hConjAbove, hAbovePair⟩ := hPlaces E F v₀ hSplit w hw
  have hSplitAway (p : Langlands.Global.FinitePlace F)
      (hpw : p ≠ w) (hpConj : p ≠ Harris.conjPlace F w) : IsSplitAt F A p (r + 1) := by
    have hp : p.asIdeal.LiesOver (p.under (𝓞 E)).asIdeal := ⟨rfl⟩
    have hUnder : p.under (𝓞 E) ≠ v₀ := by
      intro heq
      rw [heq] at hp
      exact (hAbovePair p hp).elim hpw hpConj
    exact hMatrix E F A (r + 1) D _ (hQuasiSplit _ hUnder) p hp
  have hCentreS := hCentre F r S hSelfDualS
  have hDivisionW := hDivisionAbove w hw
  have hDivisionConj := hDivisionAbove _ hConjAbove
  obtain ⟨T, hClosed, hFinite, hInfinite⟩ :=
    hJL E F A r D S P w χ hχ hSχ b hb hCST hG hCentreS
      hDistinct hDivision hDivisionW hDivisionConj hSplitAway hP
      hSquareW hSquareConj hSuperW hSuperConj
  have hStabilityAt := hStability E F A r D S P w χ hχ hSχ b hb
  have hStabilitySource := hStabilityAt hCST hG hCentreS hDistinct hDivision hDivisionW
    hDivisionConj hSplitAway hP hSquareW hSquareConj hSuperW hSuperConj hSelfDualS
  have hStabilityTarget := hStabilitySource (by with_reducible exact T)
    (by with_reducible exact hClosed)
  have hStable := hStabilityTarget (by with_reducible exact hFinite)
    (by with_reducible exact hInfinite)
  have hTransferAt := @hTransfer hCompact adelicAlgebra adelicTower hDivision hSignature
    v₀ hSplit hDivisionAbove hQuasiSplit
  have hTransferSource := hTransferAt S P w hw hRegularS hSelfDualS hP hSuperW
    χ hχ hSχ b hb
  have hTransferTarget := hTransferSource hCST hG (by with_reducible exact T)
    (by with_reducible exact hClosed)
  have hOccurs := hTransferTarget (by with_reducible exact hFinite)
    (by with_reducible exact hInfinite) (by with_reducible exact hStable)
  rw [← hClass]
  exact hOccurs

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
