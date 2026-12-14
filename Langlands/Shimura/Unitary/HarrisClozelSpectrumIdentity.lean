import Langlands.Shimura.Unitary.HarrisClozelSpectrumExtension
import Langlands.Shimura.Unitary.HarrisClozelTwistedIsotypicTrace
import Langlands.Shimura.Unitary.HarrisClozelRestrictedTest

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
  (c : ∀ q : AwayPlaces ℚ t, TraceCharts D q.1)
  (a : ∀ q : AwayPlaces ℚ t, PrimeTests F r q.1)

open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
namespace TraceChartMaps
open Langlands.Analysis.OperatorIdeals
open Langlands.Global.RestrictionSplitCentre

local notation "Hd" => AdelicGroupPoints F Gd
local notation "Hu" => AdelicGroupPoints ℚ G₀

/-- Use pullback by the inverse involution for the twisted trace and the identity
for the ordinary trace. -/
def IsCanonicalPair : Prop :=
  X.twist = (divisionCanonicalTwistIsometry D (isDivision_of_divisionRing D) hG).toContinuousLinearEquiv.toContinuousLinearMap ∧
  Y.twist = ContinuousLinearMap.id ℂ _

variable (T : Finset (AwayPlaces ℚ t))
local notation "Tbig" => t ∪ T.map (Function.Embedding.subtype _)
local notation "up" => B.blockCorners (fun q => (M.maps q (c q)).upper) a
local notation "lo" => fun q => (M.maps q (c q)).lower (a q)

theorem upper_restrictedTest (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w))
    (hj : ∀ w : W, (J w.1).toSubgroup = U (.inr w.1))
    (φ : ∀ w, PlaceGroupPoints F Gd w → ℂ)
    (hφ : ∀ w : Global.FinitePlace F, ⇑(M.upperTests X c a w) = φ (.inr w))
    (hinf : infiniteProductTest F φ = X.inf) :
    restrictedTest F (divisionTestPlaces E F Tbig) φ U = X.extended (primeBlockSupport F t T) up := by
  rw [divisionTestPlaces_primeBlockSupport,
    restrictedTest_eq_spectral F _ φ U J (fun w hw => hj ⟨w, fun h => hw (Finset.mem_union_left _ h)⟩)
      (M.upperTests X c a) (fun w _ => hφ w), hinf]
  rfl

theorem lower_restrictedTest (hk : ∀ q : Q, (K q.1).toSubgroup = unitaryGoodLevels D (.inr q.1))
    (g : ∀ v, PlaceGroupPoints ℚ G₀ v → ℂ)
    (hg : ∀ q : Global.FinitePlace ℚ, ⇑(M.lowerTests Y c a q) = g (.inr q))
    (hinf : infiniteProductTest ℚ g = Y.inf) :
    restrictedTest ℚ (Finset.univ.disjSum Tbig) g (unitaryGoodLevels D) = Y.extended T lo := by
  rw [restrictedTest_eq_spectral ℚ _ g _ K (fun q hq => hk ⟨q, fun h => hq (Finset.mem_union_left _ h)⟩)
    (M.lowerTests Y c a) (fun q _ => hg q), hinf]
  rfl

theorem hasTrace_of_comparison (hpair : IsCanonicalPair X Y) (b : ℂ)
    (φ : Hd → ℂ) (g : Hu → ℂ)
    (eφ : φ = X.extended (primeBlockSupport F t T) up) (eg : g = Y.extended T lo)
    (hφ : IsAdelicTestFunction F Gd φ) (hg : IsAdelicTestFunction ℚ G₀ g)
    (hi : Integrable φ (Measure.haar : Measure Hd)) (hj : Integrable g (Measure.haar : Measure Hu))
    (he : operatorTrace (divisionCanonicalTwistedIntegratedAction D (isDivision_of_divisionRing D) hG φ hi) =
      b * operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ g hj)) :
    ∃ z : ℂ, X.HasTrace (primeBlockSupport F t T) up (b * z) ∧ Y.HasTrace T lo z := by
  have hx := (divisionCanonicalTwistedTraceExpansion D (isDivision_of_divisionRing D) hG φ hφ hi).1
  have hy := (rationalUnitaryCanonicalTraceExpansion D (isDivision_of_divisionRing D) hG₀ g hg hj).1
  refine ⟨operatorTrace (canonicalIntegratedAction ℚ G₀ hG₀ g hj), ?_, ?_⟩
  · unfold SpectrumTest.HasTrace
    rw [← eφ, hpair.1]
    exact ⟨hi, hx, he⟩
  · unfold SpectrumTest.HasTrace
    rw [← eg, hpair.2]
    exact ⟨hj, hy, rfl⟩

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
