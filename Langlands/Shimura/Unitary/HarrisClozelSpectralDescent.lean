import Langlands.Shimura.Unitary.HarrisClozelSignatureDescent
import Langlands.Shimura.Unitary.HarrisClozelSignatureSpectrum
import Langlands.Shimura.Unitary.HarrisClozelSpectralSelection

/-! # Descent from compatible spectra and a detecting family -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData FiniteUnitary
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}

open Langlands.Automorphic.Unramified.WeakInduction Langlands.TraceFormula

variable {t : Finset (Global.FinitePlace ℚ)}
  {J : ∀ w : Global.FinitePlace F,
    OpenSubgroup (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))}
  {hJ : ∀ w, IsCompact (J w : Set (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)))}
  {K : ∀ q : Global.FinitePlace ℚ,
    OpenSubgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  {hK : ∀ q, IsCompact (K q : Set (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)))}
  {mD : ∀ w : Global.FinitePlace F,
    Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))}
  [∀ w, (mD w).IsHaarMeasure]
  {mU : ∀ q : Global.FinitePlace ℚ,
    Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  [∀ q, (mU q).IsHaarMeasure]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "Q" => AwayPlaces ℚ t
local notation "S" => numberFieldExceptionalPreimage (L := F) t
local notation "W" => AwayPlaces F S
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {μinf : Measure (InfiniteAdelicGroupPoints F (divisionGroup (E := F) (A := A)))}
  {νinf : Measure (InfiniteAdelicGroupPoints ℚ D.rationalUnitaryGroupScheme)}
  (B : TraceSpectrum hG J hJ mD μinf (numberFieldExceptionalPreimage (L := F) t))
  (R : TraceSpectrum hG₀ K hK mU νinf t)
variable {B R}
  (M : TraceChartMaps D t J hJ K hK mD mU) (X : SpectrumTest B) (Y : SpectrumTest R)

open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
namespace TraceChartMaps
open Langlands.BaseChange Langlands.ClassFieldTheory.Global Langlands.Algebra
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open Langlands.Analysis.OperatorIdeals Filter
open scoped TensorProduct CompactlySupported
variable
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

open Langlands.Global.AdelicFunctoriality HarrisClozelArchimedeanTests
open scoped Classical PlaceFactor
attribute [local instance] complexGroup_borelSpace subgroupBorelSpace' subgroupSecondCountable'
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology

set_option hygiene false in
local notation "GQ" => divisionRationalGroup D
set_option hygiene false in
local notation "Gℝ" => (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary
set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement (r + 1) (I := E →+* ℝ) C.distinguished

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup (r + 1)))
  (μU : Measure (noncompactInvolution (r + 1)).unitary)
  (ν : Jdef → Measure (compactInvolution (r + 1)).unitary)
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
variable [IsCMField F]
  [∀ τ, (μG τ).IsHaarMeasure]
  [μU.IsHaarMeasure]
  [∀ i, (ν i).IsHaarMeasure]
  [MeasurableSpace Kc] [BorelSpace Kc]
  {m : Global.FinitePlace ℚ → ℕ} (σ : ∀ q, Fin (m q) ≃ FinitePlacesAbove E q)

variable {V₂ : Type} [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ξK : Representation ℂ Gℝ V₂}
  {ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V₂}
  [MeasurableSpace Gℝ] [BorelSpace Gℝ]
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.OperatorDeterminantSlice
open scoped NumberField
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup
attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup
variable [CompactSpace (AdeleQuotient F)] [Module.Finite ℚ A]
  {Sπ : CuspidalOperatorRealization F r} {P : CuspidalSpectralPresentation.{0, 0} Sπ}
  {hCST : CentralSplitTorusCharacterStatement.{0}}
  {T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)}
  {hd : D.IsDivision} {hT : IsUniqueClosedCopy T} {hs : IsInvolutionStable D T.toRepresentation}
  {L : DetectingFamily (divisionRealBaseSummand T D hd hT hs)}
  {mp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v))}
  [∀ v, (mp v).IsHaarMeasure]
  {mi : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A)))}
  (Z : RealBaseFactorization D T hd hT hs (fun v => (L.pair v).factor) J mp mi)

/-- The division factor at the selected place is the first test of a selection pair. -/
def HasDivisionSelection (L : DetectingFamily (divisionRealBaseSummand T D hd hT hs))
    (w : Global.FinitePlace F) : Prop :=
  ∃ (V : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints F Gd (.inr w)) V)
    (ha : Langlands.IsAdmissible τ) (b : DivisionSelectionTests w r Measure.haar τ ha),
    L.division w = b.factors 0

variable [∀ q, (mU q).IsMulRightInvariant] [μinf.IsHaarMeasure]

include M σ in
/-- Spectral descent using the same detecting family for the transfer, the regular
auxiliary place and the supercuspidal selection. -/
theorem hasUnitaryDescent_of_spectra (B : TraceSpectrum hG J hJ mD μinf S)
    (R : TraceSpectrum hG₀ K hK mU νinf t)
    (hΦ : IsCMSection E F Φ)
    (hself : Sπ.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {ψ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hψ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) ψ)
    (hS : Sπ.realization.HasInfinitesimalCharacter ψ)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : Sπ.realization.HasCentralCharacter χ) (b : Sπ.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct Sπ.realization b)
    (h : IsInfiniteTransfer (A := A) (adelicCompletion Sπ χ hχ hSχ b hb).action T.toRepresentation)
    (hcoef : C.IsClozelCoefficient wt ξK ξ)
    (tests : HarrisClozelArchimedeanTests (clozelCoefficientWeight Φ wt) hcoef.2.2.2 μG μU ν)
    (hm : realBaseSignatureHaar D C hΦ μG = mi) (hν : νinf = signatureInfiniteHaar C μU ν)
    (hrank : 1 < r + 1)
    (hn : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (hqs : ∀ w : Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution (r + 1) w)
    (ht : divisionBadPlaces D ⊆ Finset.univ.disjSum t)
    (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w)) (hU : IsUniformlyIntegral F Gd U)
    (hu : ∀ x : AG, ∀ᶠ w : Global.FinitePlace F in cofinite, atPlace F Gd (.inr w) x ∈ U (.inr w))
    (hcomp : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (hj : ∀ w : W, (J w.1).toSubgroup = U (.inr w.1))
    (hk : ∀ l : Q, (K l.1).toSubgroup = unitaryGoodLevels D (.inr l.1))
    (a : AuxiliaryRegularPlace D P) (hq : a.q ∈ t) (u : FinitePlacesAbove F a.v.1)
    (hr : a.RegularAt (divisionRealBaseSummand T D hd hT hs) u (L.pair a.v.1))
    (w : Global.FinitePlace F) (hw : w ∈ S) (hw' : Harris.conjPlace F w ∈ S)
    (hdat : IsTwoPlaceDivisionDatum A r w (Harris.conjPlace F w))
    (hfin : HasFiniteTransferAtPair P T w) (hsel : HasDivisionSelection L w)
    (s : Finset (Global.FinitePlace E)) (hsb : Z.bad ⊆ s)
    (hst : ∀ p, p ∈ S ↔ p.under (𝓞 E) ∈ s) :
    HasUnitaryDescent C hCST P hG₀ := by
  have : νinf.IsHaarMeasure := hν.symm ▸ signatureInfiniteHaar_isHaar C μU ν
  let _ : u.1.asIdeal.LiesOver a.v.1.asIdeal := u.2
  obtain ⟨X, Y, hf, _, hp, hi, hc⟩ := M.exists_signatureSpectrum (B := B) (R := R)
    C μG μU ν σ tests hΦ L hn hqs ht U hU hu hcomp hj hk a.q hq a.v u.1 a.split (a.chart u)
    (L.regular a u hr)
  obtain ⟨V, τ, hτ, sel, hsel⟩ := hsel
  have hsel' := X.supercuspidalSupport_of_selection hCST r w hw sel
    ((congrFun hf w).trans hsel)
  have hφ := Z.detectsInfinite_signature C hΦ μG Sπ hself ha hψ hS χ hχ hSχ b hb h tests hm
  have hX := hi.1.symm.trans (signatureDivision_infinite C μG μU ν tests hΦ (fun w => X.fin w))
  have hdesc := M.exists_finiteDescent X Y Z hc w hw hw' hdat hfin hsel' s hsb hst
    (realBaseSignatureTest D C hΦ tests.twistedTest) hφ hX hf hp.1
  exact hasUnitaryDescent_of_signatureCoefficient C μG μU ν Y hCST P ha hψ hS hcoef tests
    hd hrank hν hi.2 hp.2 (M.traceClass X Y hc).2 hdesc

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
