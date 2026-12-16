import Langlands.Shimura.Unitary.HarrisClozelExceptionalPlaces

/-! # Unitary descent from a detecting family -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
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

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "G₀" => D.rationalUnitaryGroupScheme
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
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
local notation "Gℝ" => (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary
set_option hygiene false in
local notation "Jdef" => {i : E →+* ℝ // i ≠ C.distinguished}
set_option hygiene false in
local notation "Kc" => harrisFactorComplement (r + 1) (I := E →+* ℝ) C.distinguished

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup (r + 1)))
  (μU : Measure (noncompactInvolution (r + 1)).unitary)
  (ν : Jdef → Measure (compactInvolution (r + 1)).unitary)
variable [IsCMField F]
  [∀ τ, (μG τ).IsHaarMeasure]
  [μU.IsHaarMeasure]
  [∀ i, (ν i).IsHaarMeasure]
  [MeasurableSpace Kc] [BorelSpace Kc]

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

open TraceChartMaps ClozelPadicPlace

/-- A detecting family with the regular and selection tests at their specified places. -/
def HasFiniteDetection (P : CuspidalSpectralPresentation.{0, 0} Sπ)
    (T : Subrepresentation (canonicalL2RightAction F Gd hCST hG))
    (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
    (w : Global.FinitePlace F) : Prop :=
  ∃ (a : AuxiliaryRegularPlace D P) (u : FinitePlacesAbove F a.v.1)
    (L : DetectingFamily (divisionRealBaseSummand T D hd hT hs)),
    a.RegularAt (divisionRealBaseSummand T D hd hT hs) u (L.pair a.v.1) ∧ HasDivisionSelection L w

omit [Module.Finite ℚ A] in
theorem HasFiniteTransferAtPair.detection {w : Global.FinitePlace F}
    (hfin : HasFiniteTransferAtPair P T w) (hd : D.IsDivision) (hT : IsUniqueClosedCopy T)
    (hs : IsInvolutionStable D T.toRepresentation) {v₀ : Global.FinitePlace E}
    [w.asIdeal.LiesOver v₀.asIdeal] (hv : IsSplitPlace E F v₀)
    (hqs : ∀ v : Global.FinitePlace E, v ≠ v₀ → IsQuasiSplitAt D.toSecondKindInvolution (r + 1) v)
    (hnv : HarrisClozelTwistedTraceNonvanishing)
    (hP : ∀ p, (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    (hsc : (P.localComponent w).IsSupercuspidal) : HasFiniteDetection P T hd hT hs w := by
  obtain ⟨a, ha⟩ := exists_auxiliaryRegularPlace D P {v₀.under (𝓞 ℚ)}
  have hne : v₀ ≠ a.v.1 := by
    intro e
    apply ha
    rw [e, finitePlacesAbove_under a.q a.v]
    exact Finset.mem_singleton_self _
  let u := placeAbove F a.v.1
  exact ⟨a, u, hfin.exists_family hd hT hs hv hqs hnv hP hsc a hne u⟩

/-- Choose compatible comparison spectra and maps for the local tests. -/
theorem hasUnitaryDescent_of_detection (hFL : UnitarySphericalFundamentalLemma)
    (hBC : UnitarySphericalBaseChangeExistence) (hG₀ : IsConnectedReductive G₀)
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
    (hrank : 1 < r + 1)
    (hn : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (hqs : ∀ w : Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution (r + 1) w)
    (w : Global.FinitePlace F)
    (hdat : IsTwoPlaceDivisionDatum A r w (Harris.conjPlace F w))
    (hfin : HasFiniteTransferAtPair P T w) (hdet : HasFiniteDetection P T hd hT hs w) :
    HasUnitaryDescent C hCST P hG₀ := by
  obtain ⟨a, u, L, hr, hsel⟩ := hdet
  obtain ⟨J⟩ := hdat.spectralLevels
  obtain ⟨K, hk⟩ := exists_unitarySpectralLevels D
  have : (realBaseSignatureHaar D C hΦ μG).IsHaarMeasure := realBaseSignatureHaar_isHaar D C hΦ μG
  obtain ⟨Z⟩ := nonempty_realBaseFactorization D T hd hT hs (fun v => (L.pair v).factor) J.level
    (J.realBase (E := E)).measure (realBaseSignatureHaar D C hΦ μG) J.compact J.integral J.eventual
    (Eventually.of_forall (J.realBase (E := E)).volume)
  obtain ⟨t, ht⟩ := exists_comparisonSet D J a.q w (Harris.conjPlace F w) Z.bad
  have : (Measure.haar : Measure (AdelicGroupPoints ℚ G₀)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 ℚ G₀ hG₀
  have : ∀ q, (K.measure q).IsMulRightInvariant := K.rightInvariant
  have := signatureInfiniteHaar_isHaar C μU ν
  obtain ⟨B⟩ := J.spectrum hG (divisionAlgebraUnitsCompactQuotient F A hd hG).2.1 Measure.haar
    (numberFieldExceptionalPreimage t)
  obtain ⟨R⟩ := K.spectrum hG₀ (D.compactSpace_rationalUnitaryCanonicalQuotient hd hG₀)
    (signatureInfiniteHaar C μU ν) t
  obtain ⟨M⟩ := nonempty_traceChartMaps (D := D) B R hFL hBC ht.good J.allPlaces ht.compatible
    (fun _ => rfl) (fun q => hk _ (ht.good q))
  let σ (q : Global.FinitePlace ℚ) := (Fintype.equivFin (FinitePlacesAbove E q)).symm
  exact M.hasUnitaryDescent_of_spectra (L := L) C μG μU ν σ Z B R hΦ hself ha hψ hS χ hχ hSχ b hb h
    hcoef tests rfl rfl hrank hn hqs ht.bad J.allPlaces J.integral J.eventual ht.compatible
    (fun _ => rfl) (fun q => hk _ (ht.good q)) a ht.auxiliary u hr w ht.first ht.second hdat hfin
    hsel (numberFieldExceptionalPreimage t) ht.realBase (comparison_preimage_iff E t)

end Langlands.Shimura.HarrisClozel
