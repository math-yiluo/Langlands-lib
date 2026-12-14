import Langlands.Shimura.Unitary.HarrisClozelUnitaryWeightTrace
import Langlands.Shimura.Unitary.HarrisClozelSignatureSign
import Langlands.Shimura.Unitary.HarrisClozelTraceMeasures

/-! # The trace identity with signature tests -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

open private instIsMulRightInvariantMapCentralizer' from Langlands.Shimura.Unitary.HarrisClozelGeometricMatchedUnits


open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "Nd" => normOneSubgroup F Gd
set_option hygiene false in
local notation "Γ" => rationalNormOneSubgroup F Gd
set_option hygiene false in
local notation "s" => D.involution.baseChange (Adeles E)
set_option hygiene false in
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

attribute [local instance] instIsMulRightInvariantMapCentralizer'

set_option hygiene false in
local notation "N₀" => normOneSubgroup ℚ G₀
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "H₀" => AdelicGroupPoints ℚ G₀

open FiniteUnitary

/-- The total weights agree at every regular norm represented by a rational unitary
point, for any regular bi-invariant fibre Haar measure and compatible quotient. -/
def HasMatchingUnitaryWeights (hG : IsConnectedReductive Gd) (φ : C_c(AG, ℂ)) (f : H₀ → ℂ) : Prop :=
  ∀ (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
    (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ))),
    IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd) μF νF →
    divisionFibreTotalWeight D δ νF (canonicalNormOneTest F Gd hG φ) =
      unitaryContributingTotalWeight D hG₀ δ hq
        (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ f)

/-- The trace identity for factored division tests with associated real factors
and elliptic identities at the distinguished place. -/
theorem divisionTwistedTrace_eq_half_unitaryTrace_of_signatureWeights
    [IsCMField F] [FiniteDimensional E A]
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hn : 3 ≤ n ∨ ∃ ρ, ρ ≠ C.distinguished)
    (hqs : ∀ w : Langlands.Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution n w)
    (hG : IsConnectedReductive Gd)
    (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
    [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
    [Algebra.IsCentral (FiniteCompletion F p) Δ]
    (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
    (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (φ : AG → ℂ) (hφ : IsAdelicTestFunction F Gd φ)
    (hφI : Integrable φ (Measure.haar : Measure AG))
    (hfac : IsAdelicFactorization F S fLocal U φ)
    (hsupp : HasRegularTwistedNormSupport D p tp φ)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure] [μreal.IsMulRightInvariant]
    (f : H₀ → ℂ) (hf : IsAdelicTestFunction ℚ G₀ f)
    (hfI : Integrable f (Measure.haar : Measure H₀))
    (ha : HasAssociatedRealFactors D C S fLocal)
    (hep : HasEllipticSignatureFactor D C C.distinguished S fLocal μreal)
    (hreg : ∀ q : Γ₀, IsUnitaryContributingPoint D hG₀ f q →
      IsRegular F A ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ))
    (hm : HasMatchingUnitaryWeights D hG₀ hG ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩ f) :
    operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG φ
        hφI) =
      operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ f hfI) / 2 := by
  classical
  choose μF νF νΓF hμF hμR hμI hcompat using hasDivisionGeometricMeasures_fibre D hG
  refine divisionTwistedTrace_eq_half_unitaryTrace_of_signInvariantWeights D hG₀ hG p tp S
    fLocal U φ hφ hφI hfac hsupp f hf hfI μF νF (fun δ => (hcompat δ).1) νΓF
      (fun δ => (hcompat δ).2) ?_ ?_ ?_ hreg ?_ ?_
  · intro z
    obtain ⟨μC, νC, νΓ, _, _, hμ, hν, hνΓ⟩ :=
      hasDivisionGeometricMeasures_twistedCentralizer D hG z
    exact ⟨μC, νC, νΓ, hμ, inferInstance, inferInstance, hν, hνΓ⟩
  · intro δ hδ hu _
    exact hasRealSignInvariantFibreIntegrals_of_signature D C C.distinguished S fLocal μreal δ
      hn hu hep hG U ⟨⟨φ, hφ.1.1⟩, hφ.2.1⟩ hfac (μF δ) (νF δ) (hcompat δ).1
  · intro δ hδ hno x _ hx
    exact hasObstructedRealFactor_of_no_unitary_conj D C S fLocal δ hqs ha hno x.val hx
  · intro δ hδ q hq
    exact exists_isCompatible_divisionUnitaryOrbit D hG₀ hG δ q hq (μF δ)
  · intro δ hδ q hq
    exact hm δ q hq (μF δ) (νF δ) (hcompat δ).1

end Langlands.Shimura.HarrisClozel
