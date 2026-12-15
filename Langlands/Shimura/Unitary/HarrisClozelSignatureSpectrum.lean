import Langlands.Shimura.Unitary.HarrisClozelSpectrumConstruction
import Langlands.Shimura.Unitary.HarrisClozelRegularMultiplier

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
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
  {κ : (E →+* ℝ) → Fin (r + 1) → ℤ} {hξ : IsHarrisUnitaryDifferential ξK ξ}
  (tests : HarrisClozelArchimedeanTests κ hξ μG μU ν) (hΦ : IsCMSection E F Φ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : RealBaseAction D H} (L : DetectingFamily ρ)

/-- The unitary test over a rational prime obtained by taking all the local
factors above that prime in their specified order. -/
def unitaryPrimeTest (q : Global.FinitePlace ℚ) : SchwartzBruhat (PlaceGroupPoints ℚ G₀ (.inr q)) :=
  ⟨finiteUnitaryProduct D q (σ q) (fun v => L.unitary v),
    finiteUnitaryProduct_regular D q (σ q) (fun v => L.unitary v)
      (fun v => ⟨(L.unitary v.1).locallyConstant, (L.unitary v.1).hasCompactSupport⟩)⟩

variable [∀ q, (mU q).IsMulRightInvariant]
  [μinf.IsHaarMeasure] [νinf.IsHaarMeasure]

/-- A detecting family with regular support over one exceptional prime gives
spectral tests with the signature factors and the trace comparison. -/
theorem exists_signatureSpectrum
    (hn : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (hqs : ∀ w : Global.FinitePlace E, ¬ IsSplitPlace E F w →
      IsQuasiSplitAt D.toSecondKindInvolution (r + 1) w)
    (ht : divisionBadPlaces D ⊆ Finset.univ.disjSum t)
    (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w)) (hU : IsUniformlyIntegral F Gd U)
    (hu : ∀ x : AG, ∀ᶠ w : Global.FinitePlace F in cofinite, atPlace F Gd (.inr w) x ∈ U (.inr w))
    (hcomp : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (hj : ∀ w : W, (J w.1).toSubgroup = U (.inr w.1))
    (hk : ∀ l : Q, (K l.1).toSubgroup = unitaryGoodLevels D (.inr l.1))
    (q : Global.FinitePlace ℚ) (hq : q ∈ t) (v : FinitePlacesAbove E q)
    (p : Global.FinitePlace F) [hp : p.asIdeal.LiesOver v.1.asIdeal]
    (hs : IsSplitPlace E F v.1)
    {Δ : Type} [Ring Δ] [IsSimpleRing Δ] [Algebra (FiniteCompletion F p) Δ]
    [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
    (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
    (hr : HasSplitRegularSupport D q v p hs tp (fun w => L.division w) (fun u => L.unitary u)) :
    ∃ (X : SpectrumTest B) (Y : SpectrumTest R), X.fin = L.division ∧
      Y.fin = unitaryPrimeTest σ L ∧ IsCanonicalPair X Y ∧
      HasSignatureTests X Y C μG μU ν tests hΦ ∧ M.Comparison X Y := by
  obtain ⟨i, rfl⟩ := (σ q).surjective v
  let X := B.ofFactors
    (divisionCanonicalTwistIsometry D (isDivision_of_divisionRing D) hG).toContinuousLinearEquiv.toContinuousLinearMap
    (signatureDivisionTests D C tests hΦ (fun w => L.division w))
    (signatureDivisionTests_archimedean D C tests hΦ _ hG) L.division (fun _ _ => rfl)
    (M.division_dim B U hcomp hj)
  let Y := R.ofFactors (ContinuousLinearMap.id ℂ _)
    (signatureUnitaryTests D C tests (fun l => unitaryPrimeTest σ L l))
    (signatureUnitaryTests_archimedean D C tests _ hG₀) (unitaryPrimeTest σ L)
    (fun _ _ => rfl) (M.unitary_dim R hk)
  have hpairs : IsCanonicalPair X Y := ⟨rfl, rfl⟩
  have hinf : HasSignatureTests X Y C μG μU ν tests hΦ := ⟨rfl, rfl⟩
  refine ⟨X, Y, rfl, rfl, hpairs, hinf, ?_⟩
  let _ : ∀ z, (L.pair z).mD.IsHaarMeasure := fun z => (L.pair z).haarD
  let _ : ∀ z, (L.pair z).mU.IsHaarMeasure := fun z => (L.pair z).haarU
  exact M.comparison_of_regularMatching X Y C μG μU ν σ tests hΦ
    (fun z => (L.pair z).mD) (fun z => (L.pair z).mU) q i p hs tp
    hn hqs ht U hU hu hcomp hj hk hq (fun z => L.unitary z) (fun _ _ => rfl)
    ⟨L.matching t, hr⟩ hpairs hinf

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
