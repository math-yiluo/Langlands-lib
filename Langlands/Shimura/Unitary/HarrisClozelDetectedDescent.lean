import Langlands.Shimura.Unitary.HarrisClozelSpectralDetection

/-! # Finite descent from detection and comparison -/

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

local notation "C[" w "]" => HeckeAlgebra.Corner (μp w) (U w) (hU w)
variable {hG U hU μp μinf S} {D : TraceSpectrum hG U hU μp μinf S}
  (X : SpectrumTest D)

/-- Trace class of the original twisted test without extra corner factors. -/
def SpectrumTest.TraceClass : Prop :=
  IsTraceClass (canonicalIntegratedAction F G hG _ X.int ∘L X.twist)

theorem SpectrumTest.traceClass_of_empty {a : ∀ w : AwayPlaces F S, C[w.1]} {z : ℂ}
    (h : X.HasTrace ∅ a z) : X.TraceClass := by
  have he : X.extended ∅ a = L2Factorization.restrictedTest F G U X.inf X.fin S := by
    simp only [SpectrumTest.extended, Finset.map_empty, Finset.union_empty]
    funext x
    unfold L2Factorization.restrictedTest
    apply congrArg (fun f => Set.indicator _ f x)
    funext y
    apply congrArg (_ * ·)
    exact Finset.prod_congr rfl fun p hp => by rw [D.extendCorners_old X.fin a p hp]
  unfold SpectrumTest.HasTrace at h
  rw [he] at h
  exact h.choose_spec.1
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

variable {B R} [μinf.IsHaarMeasure] [νinf.IsHaarMeasure]
  (M : TraceChartMaps D t J hJ K hK mD mU) (X : SpectrumTest B) (Y : SpectrumTest R)

namespace TraceChartMaps

omit [μinf.IsHaarMeasure] [νinf.IsHaarMeasure] in
/-- The comparison at empty additional support supplies both trace-class hypotheses. -/
theorem traceClass (hc : M.Comparison X Y) : X.TraceClass ∧ Y.TraceClass := by
  let c : ∀ q : Q, TraceCharts D q.1 :=
    fun q => ⟨divisionGoodChart D (M.good q), isTraceChart_good (M.good q)⟩
  obtain ⟨d, _, hd⟩ := hc c ∅
  obtain ⟨z, hx, hy⟩ := hd (fun _ _ => 0)
  rw [show primeBlockSupport F t ∅ = ∅ by simp [primeBlockSupport]] at hx
  exact ⟨X.traceClass_of_empty hx, Y.traceClass_of_empty hy⟩

variable [IsCMField F] [CompactSpace (AdeleQuotient F)] [Module.Finite ℚ A]
  {C : CuspidalOperatorRealization F r} {P : CuspidalSpectralPresentation.{0, 0} C}
  {hCST : CentralSplitTorusCharacterStatement.{0}}
  {T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)}
  {hd : D.IsDivision} {hT : IsUniqueClosedCopy T} {hs : IsInvolutionStable D T.toRepresentation}
  {L : DetectingFamily (divisionRealBaseSummand T D hd hT hs)}
  {mp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v))}
  [∀ v, (mp v).IsHaarMeasure]
  {mi : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A)))}
  (Z : RealBaseFactorization D T hd hT hs (fun v => (L.pair v).factor) J mp mi)

/-- Detection, selection and comparison give one unitary summand with nonzero
coefficient and the full finite descent property for the presentation. -/
theorem exists_finiteDescent (hc : M.Comparison X Y)
    (w : Global.FinitePlace F) (hw : w ∈ S) (hw' : Harris.conjPlace F w ∈ S)
    (hdat : IsTwoPlaceDivisionDatum A r w (Harris.conjPlace F w))
    (hfin : HasFiniteTransferAtPair P T w) (hsel : X.SupercuspidalSupport hCST r w)
    (s : Finset (Global.FinitePlace E)) (hsb : Z.bad ⊆ s)
    (hst : ∀ p, p ∈ S ↔ p.under (𝓞 E) ∈ s)
    (φ : InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A)) → ℂ)
    (hφ : Z.DetectsInfinite φ)
    (hi : X.inf = φ ∘ divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A))
    (hf : X.fin = L.division) (hx : X.twist =
      (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ j : R.parts, Y.coeff j ≠ 0 ∧ HasFiniteDescent hCST P.localComponent (R.subrep hCST j) := by
  obtain ⟨i, he, hn⟩ := Z.exists_detected_part X s hsb hst φ hφ hi hf hx (M.traceClass X Y hc).1
  have hiso := X.isolated_of_supercuspidalSupport hCST r w D.dimension _ hdat hsel i hn
  obtain ⟨j, hj, hj'⟩ := M.exists_baseChange X Y hc i hn hiso P.localComponent
    (hfin.split_factors hw hw' i he)
  exact ⟨j, hj, R.hasFiniteDescent hCST P.localComponent j hj'⟩

end TraceChartMaps
end Langlands.Shimura.HarrisClozel
