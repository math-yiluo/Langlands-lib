import Langlands.Shimura.Unitary.HarrisClozelDetectedDescent
import Langlands.Shimura.Unitary.HarrisClozelFixedLines
import Langlands.Shimura.Unitary.HarrisClozelFactoredTest
import Langlands.Shimura.Unitary.HarrisClozelRestrictedTest

/-! # Constructing spectral tests at compatible levels -/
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

open Langlands.Analysis Langlands.ClassFieldTheory.Global
open scoped NumberField
open CategoryTheory AlgebraicGeometry Langlands.TraceFormula Langlands.Analysis.OperatorIdeals
open Langlands.Global.RestrictionSplitCentre Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.Unramified.WeakInduction
namespace Langlands.Shimura.HarrisClozel
section Tests
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure] (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (S : Finset (Global.FinitePlace F))

open Langlands.HarmonicAnalysis Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.L2Factorization
variable {hG U hU μp μinf S} (D : TraceSpectrum hG U hU μp μinf S) [μinf.IsHaarMeasure]
local notation "LL" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)

/-- The selected local tests define a spectral test whenever the fixed spaces off
support have dimension at most one. -/
def TraceSpectrum.ofFactors (twist : LL →L[ℂ] LL)
    (φ : ∀ i, PlaceGroupPoints F G i → ℂ)
    (hi : ∀ w, IsArchimedeanTestAt F G w (φ (.inl w)))
    (fs : ∀ w : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr w)))
    (hf : ∀ w ∈ S, ⇑(fs w) = φ (.inr w))
    (hd : ∀ i, ∀ w : AwayPlaces F S, D.fixedDim i w.1 ≤ 1) : SpectrumTest D where
  twist := twist
  inf := infiniteProductTest F φ
  int_inf := by
    have hc : Continuous (infiniteProductTest F φ) := continuous_finsetProd _ fun w _ =>
      (hi w).1.comp (InfiniteAdelicGroupPoints.atPlace F G w).continuous_toFun
    let _ : ∀ w, T2Space (InfinitePlaceGroupPoints F G w) :=
      fun w => PlaceGroupPoints.t2Space F G (.inl w)
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_chartProduct
      (InfiniteAdelicGroupPoints.completions F G) (fun w => φ (.inl w)) (fun w => (hi w).2.1))
  fin := fs
  int := by
    let L := extendFinite F G fun w => (U w).toSubgroup
    have ht := isAdelicTestFunction_of_factorization F G S L D.integral D.eventual
      (fun p _ => ⟨(U p).isOpen, hU p⟩) φ hi
      (fun p hp => by rw [← hf p hp]; exact (fs p).property) _
      (restrictedTest_factorization F (Finset.univ.disjSum S) φ L)
    rw [← restrictedTest_eq_spectral F S φ L U (fun _ _ => rfl) fs hf]
    exact ht.1.1.integrable_of_hasCompactSupport ht.2.1
  dim := hd
end Tests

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
open AdelicGroupPoints
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup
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

variable (M : TraceChartMaps D t J hJ K hK mD mU)
namespace TraceChartMaps

include M in
/-- Off the exceptional set the CM levels are the integral matrix levels. -/
theorem division_dim (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w))
    (hu : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (hj : ∀ w : W, (J w.1).toSubgroup = U (.inr w.1))
    (i : B.parts) (w : W) : B.fixedDim i w.1 ≤ 1 := by
  have := (B.irr i).2.1.completeSpace_coe
  obtain ⟨⟨q, v⟩, rfl⟩ := (primeBlockEquiv F t).surjective w
  let c := divisionGoodChart D (M.good q)
  have he := (hj (primeBlockEquiv F t ⟨q, v⟩)).trans
    (IsTraceChart.splitLevel_eq D c (isTraceChart_good (M.good q)) hu q.2 v).symm
  unfold TraceSpectrum.fixedDim
  rw [he]
  exact split_finrank_fixedVectors_le_one (c.charts v) (Y := ModuleCat.of ℂ ((B.factor i).V v.1))
    ((B.factor i).ρ v.1) ((B.factor i).irreducible v.1) ((B.factor i).admissible v.1)

include M in
/-- At every remaining rational prime the unitary spherical Hecke algebra acts
on a space of dimension at most one. -/
theorem unitary_dim (hk : ∀ q : Q, (K q.1).toSubgroup = unitaryGoodLevels D (.inr q.1))
    (j : R.parts) (q : Q) : R.fixedDim j q.1 ≤ 1 := by
  have := (R.irr j).2.1.completeSpace_coe
  obtain ⟨q, hq⟩ := q
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  let k : Q := ⟨rationalPrimePlace p, hq⟩
  have he := (hk k).trans (isTraceChart_good (M.good k)).unitary.symm
  unfold TraceSpectrum.fixedDim
  rw [he]
  exact unitary_finrank_fixedVectors_le_one (divisionGoodChart D (M.good k)) (mU k.1)
    (V := ModuleCat.of ℂ ((R.factor j).V k.1)) ((R.factor j).ρ k.1) (M.good k).1
    ((R.factor j).irreducible k.1) ((R.factor j).admissible k.1)

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
