import Langlands.Shimura.Unitary.HarrisClozelSignatureNonvanishing
import Langlands.Shimura.Unitary.HarrisClozelCohomologicalSummand
import Langlands.Shimura.Unitary.HarrisClozelCohomologicalDescent
import Langlands.Shimura.Unitary.HarrisClozelDetectedDescent

/-! # The joint descent conclusion from one unitary signature coefficient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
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
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}

open Langlands.Automorphic.Unramified.WeakInduction Langlands.TraceFormula

variable {t : Finset (Global.FinitePlace ℚ)}
  {K : ∀ q : Global.FinitePlace ℚ,
    OpenSubgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  {hK : ∀ q, IsCompact (K q : Set (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)))}
  {mU : ∀ q : Global.FinitePlace ℚ,
    Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  [∀ q, (mU q).IsHaarMeasure]

local notation "G₀" => D.rationalUnitaryGroupScheme
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {νinf : Measure (InfiniteAdelicGroupPoints ℚ D.rationalUnitaryGroupScheme)}
  (R : TraceSpectrum hG₀ K hK mU νinf t)
open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Global.AdelicGroupPoints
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
  [μU.IsHaarMeasure]
  [∀ i, (ν i).IsHaarMeasure]
  [MeasurableSpace Kc] [BorelSpace Kc]

variable {V₂ : Type} [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  {ξK : Representation ℂ Gℝ V₂}
  {ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V₂}
  {κ : (E →+* ℝ) → Fin (r + 1) → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν)
  [MeasurableSpace Gℝ] [BorelSpace Gℝ]

open Langlands.Analysis Langlands.Global.RestrictionSplitCentre Langlands.Archimedean
open Langlands.Global.ArchimedeanGL
variable {R} (Y : SpectrumTest R)

section Division
variable [FiniteDimensional F A] [FiniteDimensional E A] [Algebra E (Adeles F)]
  [IsScalarTower E F (Adeles F)] (hΦ : IsCMSection E F Φ)
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "regroupInf" => divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A)

omit [μU.IsHaarMeasure] [∀ i, (ν i).IsHaarMeasure] [BorelSpace Kc] [MeasurableSpace Kc]
  [BorelSpace Gℝ] [MeasurableSpace Gℝ] [FiniteDimensional ℂ V₂]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] in
/-- Express the division test used in spectral comparison as the pullback of the
product test detecting the representation over the real subfield. -/
theorem signatureDivision_infinite (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ) :
    infiniteProductTest F (signatureDivisionTests D C tests hΦ φ) =
      realBaseSignatureTest D C hΦ tests.twistedTest ∘ regroupInf := by
  funext x
  simp only [Function.comp_apply, realBaseSignatureTest, complexProductTest,
    realBaseSignatureProduct, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_apply,
    infiniteProductTest]
  symm
  refine Fintype.prod_equiv (signaturePlaces hΦ) _ _ fun τ => ?_
  change _ = signatureDivisionTests D C tests hΦ φ (.inl (NumberField.InfinitePlace.mk (Φ τ))) _
  rw [signatureDivisionTests_apply]
  rfl
end Division

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup
attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup
variable [CompactSpace (AdeleQuotient F)] [Module.Finite ℚ A]
  (hCST : CentralSplitTorusCharacterStatement.{0})
  {S : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{0, 0} S)

/-- One closed irreducible unitary subrepresentation realizes all finite and
cohomological requirements simultaneously. -/
def HasUnitaryDescent (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme) : Prop :=
  ∃ T₀ : Subrepresentation (canonicalL2RightAction ℚ G₀ hCST hG₀), IsClosedIrreducible T₀ ∧
    HasFiniteDescent hCST P.localComponent T₀ ∧ HasCohomologicalDescent C S T₀

/-- A single nonzero coefficient at a summand satisfying finite descent suffices. -/
theorem hasUnitaryDescent_of_signatureCoefficient
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {ψ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (hwt : ∀ j, StrictAnti (wt j))
    (hψ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) ψ)
    (hS : S.realization.HasInfinitesimalCharacter ψ)
    (hcoef : C.IsClozelCoefficient wt ξK ξ)
    (tests : HarrisClozelArchimedeanTests (clozelCoefficientWeight Φ wt) hcoef.2.2.2 μG μU ν)
    (hd : D.IsDivision) (hn : 1 < r + 1)
    (hν : νinf = signatureInfiniteHaar C μU ν)
    (hi : infiniteProductTest ℚ (signatureUnitaryTests D C tests (fun q => Y.fin q)) = Y.inf)
    (he : Y.twist = ContinuousLinearMap.id ℂ _) (ht : Y.TraceClass)
    (hj : ∃ j : R.parts, Y.coeff j ≠ 0 ∧ HasFiniteDescent hCST P.localComponent (R.subrep hCST j)) :
    HasUnitaryDescent C hCST P hG₀ := by
  obtain ⟨j, hj, hf⟩ := hj
  have : νinf.IsHaarMeasure := hν.symm ▸ signatureInfiniteHaar_isHaar C μU ν
  refine ⟨R.subrep hCST j, R.closedIrreducible hCST j, hf, ?_⟩
  exact hasCohomologicalDescent_of_one C S (R.subrep hCST j) hwt hψ hS hcoef
    (exists_cohomology_of_signatureCoefficient C μG μU ν tests Y j hCST hd hn hcoef.2.1 hν hi he ht hj)

end Langlands.Shimura.HarrisClozel
