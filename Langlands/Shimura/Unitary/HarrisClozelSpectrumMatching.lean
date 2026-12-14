import Langlands.Shimura.Unitary.HarrisClozelSpectrumDescent
import Langlands.Shimura.Unitary.HarrisClozelSphericalExtension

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

/-- The division tests extended by the images of the spherical tuples. -/
def upperTests :=
  B.extendCorners X.fin (B.blockCorners (fun q => (M.maps q (c q)).upper) a)

/-- The unitary tests extended by the transfers of the spherical tuples. -/
def lowerTests := R.extendCorners Y.fin (fun q => (M.maps q (c q)).lower (a q))

theorem upperTests_old (w : Global.FinitePlace F) (hw : (.inr w : Place F) ∈ divisionTestPlaces E F t) :
    M.upperTests X c a w = X.fin w := by
  rw [divisionTestPlaces_eq_preimage, Finset.inr_mem_disjSum] at hw
  exact B.extendCorners_old _ _ w hw

theorem lowerTests_old (q : Global.FinitePlace ℚ) (hq : q ∈ t) :
    M.lowerTests Y c a q = Y.fin q := R.extendCorners_old _ _ q hq

theorem upperTests_new (q : Q) (w : FinitePlacesAbove F q.1) :
    ⇑(M.upperTests X c a w.1) = fun x => (M.maps q (c q)).upper w (a q) x := by
  let u := primeBlockEquiv F t ⟨q, w⟩
  change ⇑(B.extendCorners X.fin (B.blockCorners (fun q => (M.maps q (c q)).upper) a) u.1) = _
  rw [B.extendCorners_new _ _ u]
  unfold u
  rw [B.blockCorners_apply]
  rfl

theorem lowerTests_new (q : Q) :
    ⇑(M.lowerTests Y c a q.1) = fun x => (M.maps q (c q)).lower (a q) x := by
  unfold lowerTests
  rw [R.extendCorners_new _ _ q]
  rfl

local notation "GQ" => divisionRationalGroup D
local notation "aD" => levelPointHaar ℚ GQ (divisionGoodLevels D)

theorem matchingExtension [∀ q, (mU q).IsMulRightInvariant]
    {m : Global.FinitePlace ℚ → ℕ} (σ : ∀ q, Fin (m q) ≃ FinitePlacesAbove E q)
    (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)
    (hf : ∀ q ∈ t, ⇑(Y.fin q) = finiteUnitaryProduct D q (σ q) f)
    (T : Finset (Global.FinitePlace ℚ)) :
    IsMatchingExtension D σ (fun q => aD (.inr q)) mU t T (fun w => M.upperTests X c a w) f
      (fun q => M.lowerTests Y c a q) := by
  refine ⟨fun q hq => ?_, fun w _ _ => ?_, fun q _ hq => ?_⟩
  · dsimp only
    rw [M.lowerTests_old Y c a q hq, hf q hq]
  · exact ⟨(M.upperTests X c a w).locallyConstant, (M.upperTests X c a w).hasCompactSupport⟩
  refine ⟨⟨(M.lowerTests Y c a q).locallyConstant, (M.lowerTests Y c a q).hasCompactSupport⟩, ?_⟩
  have : (Measure.haar : Measure (AdelicGroupPoints F Gd)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 F Gd hG
  have : (Measure.haar : Measure (AdelicGroupPoints ℚ GQ)).IsMulRightInvariant :=
    isMulRightInvariant_of_continuousMulEquiv (divisionRationalAdelicEquiv D).symm
      (Measure.haar : Measure (AdelicGroupPoints F Gd)) _
  have := levelPointHaar_isHaar ℚ GQ (divisionGoodLevels D) (.inr q)
  have := levelPointHaar_rightInvariant ℚ GQ (divisionGoodLevels D) (.inr q)
  let u : Q := ⟨q, hq⟩
  dsimp only
  rw [show ⇑(M.lowerTests Y c a q) = _ from M.lowerTests_new Y c a u]
  apply (M.maps u (c u)).matching (σ q) (fun w => M.upperTests X c a w) (a u)
    (M.upperTests_new X c a u) (aD (.inr q))
  rw [(c u).2.division]
  exact levelPointHaar_volume ℚ GQ _ _ (isOpen_divisionGoodLevels D _)
    (isCompact_divisionGoodLevels D (M.good u))

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
