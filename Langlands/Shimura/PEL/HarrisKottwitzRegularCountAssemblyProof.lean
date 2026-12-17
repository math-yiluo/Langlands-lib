import Langlands.Shimura.PEL.HarrisKottwitzRegularCountAssemblyStatement
import Langlands.Shimura.PEL.HarrisKottwitzFibreClassification
import Langlands.Shimura.PEL.HarrisKottwitzFibreHasse
import Langlands.Shimura.PEL.HarrisKottwitzFixedPointFiniteParityProof
import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameProof
import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameRecovery
import Langlands.Shimura.Coefficients.IrreducibleAlgebraicFinite

/-! # Classifying the regular fibres from markings and deducing the count -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open IsLocalRing VirtualDatum
set_option synthInstance.maxHeartbeats 300000

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation Langlands.PrimeLocalIntegers
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

set_option maxRecDepth 5000

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀] [IsCMField K]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀))
  (P : Prerequisites.{0}) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : RationalProfiniteIntegerAdeleComparison)

omit [IsScalarTower ℚ K A] [Module.Finite ℚ A] [IsCMField K] in
/-- Remove the change of period index from the crystalline match. The field
and Frobenius are unchanged, and substitution identifies the two iterates. -/
private theorem comparison_of_periodExtension
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {r s : ℕ} (L : FrobeniusExtension.{0} p r) (e : r = s)
    (X : VirtualDatum C P v s) (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
    (δ : D.rationalInvolution.Points L.field.Carrier)
    (hm : X.MatchesAtP (periodExtension L e) Δ δ 1) :
    Nonempty (CrystalComparison L X Δ δ) := by
  subst s
  exact MatchesAtP.comparison (U₀ := L) hm

/-- The two marking directions give the level orbits in each changed
isogeny class with the Hasse parameters of the regular fibre. -/
theorem regularFibreClassification_of_reverse (frames : MarkedFrameReverseStatement) :
    RegularFibreClassificationStatement D C P compatibility h := by
  intro hdiv p _ _ hAway Dat Kp c he θ v hv m hm T U hU g RU RW μaway μp I
    q₀ _ hq cq wq f hs hf i
  refine regularFibreEquiv_of_parity (RU := RU) (RW := RW)
    hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he I i
    (fixedPoint_finiteParity P v compatibility hAway c hdiv T hv i) ?_
  intro _ B X b hc hr
  obtain ⟨away⟩ := MatchesAway.comparison hr.2.1
  obtain ⟨crystal⟩ := comparison_of_periodExtension D C P T.extension
    (traitCMTriple_period (C := C) (m := m) c T hv) X (fixedPointDieudonne v)
    (tripleRepresentative D C T i.val).delta hr.2.2
  let : CharP (LocalResidueClosure v.1) p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed (LocalResidueClosure v.1) := by
    let := placeClosedResidueAlgebra v.1
    let := placeClosedResidue_isAlgClosure v.1
    exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let d := VirtualDieudonne.primitiveSource p (LocalResidueClosure v.1)
  let w := (VirtualDieudonne.primitiveSource_coherentDual p (LocalResidueClosure v.1)).some
  exact MarkedFrame.isogenyClassEquiv (RU := RU) (RW := RW) (d := d) (wd := w)
    (away := away) (crystal := crystal) I B hc
    (markedFrameRealization (RU := RU) (RW := RW)
      hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i X away crystal)
    (frames (RU := RU) (RW := RW)
      hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i X away crystal)

variable {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)

/-- The regular point count of the Harris tower from the point-to-frame
existence direction. -/
theorem regularCount_of_reverse : RegularCountAssemblyStatement D C P compatibility h ρ := by
  intro frames hdiv hρ
  have : Module.Finite Kcoeff Vcoeff := ρ.finite_of_isIrreducible (AlgebraicClosure Kcoeff) hρ
  exact regularCount_of_classification D C P compatibility h ρ
    (regularFibreClassification_of_reverse D C P compatibility h frames) hdiv hρ

end Langlands.Shimura.PEL.KottwitzPointCount
