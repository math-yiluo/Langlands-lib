import Langlands.GroupScheme.AffinePointTotallyDisconnected
import Langlands.Shimura.Unitary.HarrisClozelSpectrumComparison
import Langlands.Shimura.Unitary.HarrisClozelTraceSplitLevels
import Langlands.Shimura.Unitary.HarrisClozelPrimeCornerMaps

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
open AdelicGroupPoints
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

/-- Charts with the same orders as the chosen good chart at a prime. -/
abbrev TraceCharts (D : CentralSimpleUnitaryData E F A (r + 1)) (q : Global.FinitePlace ℚ) :=
  {c : UnramifiedChart D.toSecondKindInvolution q (r + 1) // IsTraceChart c}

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

variable (D t J hJ K hK mD mU) in
/-- A family of matched corner maps for all trace charts at the good primes. -/
structure TraceChartMaps where
  good : ∀ q : Q, IsDivisionGoodPlace D q.1
  maps : ∀ (q : Q) (c : TraceCharts D q.1),
    PrimeCornerMaps c.1 (fun w => J w.1) (fun w => hJ w.1) (K q.1) (hK q.1)
      (fun w => mD w.1) (mU q.1)

attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
variable {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {μinf : Measure (InfiniteAdelicGroupPoints F (divisionGroup (E := F) (A := A)))}
  {νinf : Measure (InfiniteAdelicGroupPoints ℚ D.rationalUnitaryGroupScheme)}
  (B : TraceSpectrum hG J hJ mD μinf (numberFieldExceptionalPreimage (L := F) t))
  (R : TraceSpectrum hG₀ K hK mU νinf t)

include B R in
theorem nonempty_traceChartMaps (hFL : UnitarySphericalFundamentalLemma)
    (hBC : UnitarySphericalBaseChangeExistence) (hg : ∀ q : Q, IsDivisionGoodPlace D q.1)
    (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w))
    (hu : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (hj : ∀ w : W, (J w.1).toSubgroup = U (.inr w.1))
    (hk : ∀ q : Q, (K q.1).toSubgroup = unitaryGoodLevels D (.inr q.1)) :
    Nonempty (TraceChartMaps D t J hJ K hK mD mU) := by
  refine ⟨hg, fun q c => Classical.choice ?_⟩
  refine nonempty_primeCornerMaps _ _ _ _ _ _ _ hFL hBC (hg q).1 ?_ ?_ ?_ (R.vol q.1 q.2)
  · intro w
    have he := (hj (primeBlockEquiv F t ⟨q, w⟩)).trans
      (IsTraceChart.splitLevel_eq D c.1 c.2 hu q.2 w).symm
    exact SetLike.ext fun x => SetLike.ext_iff.mp he x
  · exact (hk q).trans c.2.unitary.symm
  · exact fun w => B.vol w.1 (primeBlockEquiv F t ⟨q, w⟩).2

variable {B R} [μinf.IsHaarMeasure] [νinf.IsHaarMeasure]
  (M : TraceChartMaps D t J hJ K hK mD mU) (X : SpectrumTest B) (Y : SpectrumTest R)

/-- The trace comparison for every choice of trace charts. -/
def TraceChartMaps.Comparison : Prop :=
  X.TraceComparison Y (H := fun q => PrimeTests F r q.1) (C := fun q => TraceCharts D q.1)
    (fun q c => (M.maps q c).upper) (fun q c => (M.maps q c).lower)

/-- A nonzero isolated summand with the indicated split transfers gives a single
unitary summand with base change for all trace charts at almost all good primes. -/
theorem TraceChartMaps.exists_baseChange (he : M.Comparison X Y)
    (i : B.parts) (hi : X.coeff i ≠ 0) (hiso : X.Isolated i hi)
    (π : ∀ w : Global.FinitePlace F, LocalRealization F (r + 1) w)
    (hπ : letI := (B.irr i).2.1.completeSpace_coe
          ∀ w : W, IsSplitLocalTransfer (A := A) w.1
            (ModuleCat.of ℂ (π w.1).Space) (π w.1).representation
            (ModuleCat.of ℂ ((B.factor i).V w.1)) ((B.factor i).ρ w.1)) :
    ∃ j : R.parts, Y.coeff j ≠ 0 ∧
      letI := (R.irr j).2.1.completeSpace_coe
      ∀ᶠ q : Q in Filter.cofinite, ∀ c : TraceCharts D q.1,
        IsUnramifiedBaseChange c.1 ((R.factor j).ρ q.1) (fun w => π w.1) := by
  obtain ⟨j, hj, hm⟩ := X.exists_eigenvalue_match Y
    (H := fun q => PrimeTests F r q.1) (C := fun q => TraceCharts D q.1)
    (fun q c => (M.maps q c).upper) (fun q c => (M.maps q c).lower)
    (fun q => ⟨divisionGoodChart D (M.good q), isTraceChart_good (M.good q)⟩)
    (fun q c a => ⟨invertPrimeTests a, fun w => (M.maps q c).upper_inv w a,
      (M.maps q c).lower_inv a⟩) (fun q c => (M.maps q c).separate) he i hi hiso
  have := (B.irr i).2.1.completeSpace_coe
  have := (R.irr j).2.1.completeSpace_coe
  refine ⟨j, hj, hm.mono fun q hq c => ?_⟩
  exact (M.maps q c).baseChange (V := ModuleCat.of ℂ ((R.factor j).V q.1))
    ((R.factor j).ρ q.1) ((R.factor j).admissible q.1) ((R.factor j).irreducible q.1)
    (Y := fun w => ModuleCat.of ℂ ((B.factor i).V w.1))
    (fun w => (B.factor i).ρ w.1) (fun w => ((B.factor i).admissible w.1).1)
    (fun w => π w.1) (Y.eigenvalue j hj q)
    (fun w => X.eigenvalue i hi (primeBlockEquiv F t ⟨q, w⟩))
    ((R.factor j).cornerAction_local q.1 (Y.line j hj q))
    (fun w => (B.factor i).cornerAction_local w.1 (X.line i hi (primeBlockEquiv F t ⟨q, w⟩)))
    (hq c) (Y.fixed_ne_bot j hj q) (fun w => X.fixed_ne_bot i hi (primeBlockEquiv F t ⟨q, w⟩))
    (fun w => hπ (primeBlockEquiv F t ⟨q, w⟩))

end Langlands.Shimura.HarrisClozel
