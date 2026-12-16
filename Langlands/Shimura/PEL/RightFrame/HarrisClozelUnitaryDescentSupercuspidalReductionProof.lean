import Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentSupercuspidalReductionStatement
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.Unitary.HarrisClozelDetectingDescent
import Langlands.Shimura.Unitary.UnitarySphericalBaseChangeExistenceProof
import Langlands.Shimura.Unitary.HarrisClozelTwistedTraceNonvanishingProof

/-! # Reduction of stable unitary descent with a supercuspidal component at the divided place -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped TensorProduct Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

attribute [local instance 100] LieRing.ofAssociativeRing

open NumberField _root_.Algebra
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.FiniteUnitary (IsSplitPlace IsDivisionAbove IsQuasiSplitAt)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart)
open Langlands.Automorphic
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.HarrisClozel Langlands.Shimura.UnitaryFundamentalLemma
open Langlands.Shimura.ClozelRealPlace Langlands.Shimura.ClozelPadicPlace
open Langlands.Shimura.AlgebraInvolution
open Langlands.TraceFormula
open scoped NumberField

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology
private local instance (E : Type) [Field E] [NumberField E] : Fintype (E →+* ℝ) := Fintype.ofFinite _

section Division
variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

private theorem descentOfDivisionRing
    (hFL : UnitarySphericalFundamentalLemma) (hreal : HarrisClozelRealPlaceInputs)
    (hnv : HarrisClozelTwistedTraceNonvanishing) :
    ClozelUnitaryDescentSupercuspidalStatement D C := by
  intro _ _ _ hd hn v₀ hv hdiv hqs S P w hw hreg hself hP hsc χ hχ hSχ b hb
  let _ := D.finite
  let _ := D.central
  let _ : FiniteDimensional E A := Module.Finite.trans F A
  let _ : Algebra ℚ (Adeles E) := ((algebraMap E (Adeles E)).comp (algebraMap ℚ E)).toAlgebra
  intro _ _ hCST hG T hT hfin hinf hs hG₀
  change HasFiniteTransferAtPair P T w at hfin
  change HasUnitaryDescent C hCST P hG₀
  have hdat := hfin.twoPlace (v₀ := v₀) hv hdiv ⟨hinf.choose⟩
  have hcopy := isUniqueClosedCopy_of_supercuspidal D hd w (Harris.conjPlace F w) hdat hT
    (hfin.supercuspidal hsc)
  have hdet := hfin.detection hd hcopy hs hv hqs hnv hP hsc
  have hns (v : Global.FinitePlace E) (h : ¬ IsSplitPlace E F v) :=
    hqs v (fun e => h (e.symm ▸ hv))
  obtain ⟨wt, ψ, ha, hψ, hS, W, _, _, ξK, ξ, hcoef⟩ := exists_regularCoefficient S C hreg
  have : FiniteDimensional ℂ W := hcoef.1
  let Φ := harrisCMSection E (algebraMap L F) τ₀
  have hΦ := isCMSection_harrisCMSection E (algebraMap L F) τ₀
  let _ : LocallyCompactSpace (noncompactInvolution (r + 1)).unitary :=
    locallyCompactSpace_harrisUnitaryGroup
  let _ : CompactSpace (compactInvolution (r + 1)).unitary := compactSpace_harrisDefiniteFactor
  let μG : (E →+* ℝ) → Measure (ComplexGroup (r + 1)) := fun _ => Measure.haar
  let μU : Measure (noncompactInvolution (r + 1)).unitary := Measure.haar
  let ν : {i : E →+* ℝ // i ≠ C.distinguished} → Measure (compactInvolution (r + 1)).unitary :=
    fun _ => Measure.haar
  have hwgt : IsHarrisUnitaryHighestWeight ξ (clozelCoefficientWeight Φ wt) := by
    convert hcoef.2.2.1 using 1
  obtain ⟨tests⟩ := exists_harrisClozelArchimedeanTests hreal (Nat.succ_pos r)
    (clozelCoefficientWeight_strictAnti Φ ha) hcoef.2.2.2 hcoef.2.1 hwgt μG μU ν
  let _ : MeasurableSpace (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary := borel _
  let _ : BorelSpace (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary := ⟨rfl⟩
  let _ : MeasurableSpace (harrisFactorComplement (r + 1) C.distinguished) := borel _
  let _ : BorelSpace (harrisFactorComplement (r + 1) C.distinguished) := ⟨rfl⟩
  have hmain := hasUnitaryDescent_of_detection (Sπ := S) (P := P) (hCST := hCST) (T := T)
    (hd := hd) (hT := hcopy) (hs := hs) (ξK := ξK) (ξ := ξ) (wt := wt) (ψ := ψ) C μG μU ν hFL unitarySphericalBaseChangeExistence hG₀
    hΦ hself ha hψ hS χ hχ hSχ b hb hinf hcoef tests C.rank_gt_one hn hns w hdat hfin hdet
  exact hmain

end Division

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

/-- Stable descent using spherical transfer, the real test pairs and twisted trace
nonvanishing at the nonsplit finite places. -/
theorem clozelUnitaryDescentSupercuspidal_of_three_inputs
    (hFL : UnitarySphericalFundamentalLemma) (hreal : HarrisClozelRealPlaceInputs)
    (hnv : HarrisClozelTwistedTraceNonvanishing) :
    ClozelUnitaryDescentSupercuspidalStatement D C := by
  intro hc hAF hEF hd
  suffices h : ClozelUnitaryDescentSupercuspidalStatement D C from @h hc hAF hEF hd
  exact @descentOfDivisionRing E F A _ _ _ _ _ _ _ _ _ (D.divisionRingOfIsDivision hd)
    _ _ _ _ _ _ r D L _ _ _ _ _ τ₀ C _ hFL hreal hnv

/-- The nonsplit finite-place input follows from local twisted trace nonvanishing. -/
theorem clozelUnitaryDescentSupercuspidal_of_inputs :
    ClozelUnitaryDescentSupercuspidalReductionStatement D C :=
  fun hFL hreal =>
    clozelUnitaryDescentSupercuspidal_of_three_inputs D C hFL hreal
      harrisClozelTwistedTraceNonvanishing

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
