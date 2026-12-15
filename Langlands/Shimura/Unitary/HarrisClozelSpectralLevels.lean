import Langlands.Shimura.Unitary.HarrisClozelSpectralDescent
import Langlands.Shimura.Unitary.HarrisClozelSphericalExtension
import Langlands.TraceFormula.FiniteAlgebraIntegralSplitTail

/-! # Compact open levels and normalized local measures for spectral descent -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel
open Filter Langlands.Global.AdelicFunctoriality Langlands.Global.RestrictionSplitCentre
open Langlands.JacquetLanglands
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000

section General
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Compact open levels integral for all regular functions almost everywhere
and containing the components of each adelic point almost everywhere. -/
structure SpectralLevels (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] where
  level : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))
  compact : ∀ v, IsCompact (level v : Set (PlaceGroupPoints F G (.inr v)))
  integral : IsUniformlyIntegral F G (extendFinite F G fun v => (level v).toSubgroup)
  eventual : ∀ x : AdelicGroupPoints F G, ∀ᶠ v in cofinite, atPlace F G (.inr v) x ∈ level v

namespace SpectralLevels
variable (J : SpectralLevels F G)

/-- Extend the levels to all places by taking the full group at infinity. -/
def allPlaces : ∀ i, Subgroup (PlaceGroupPoints F G i) :=
  extendFinite F G fun v => (J.level v).toSubgroup

/-- The local Haar measure giving the chosen level volume one. -/
def measure (v : Global.FinitePlace F) : Measure (PlaceGroupPoints F G (.inr v)) :=
  levelPointHaar F G J.allPlaces (.inr v)

instance haar (v : Global.FinitePlace F) : (J.measure v).IsHaarMeasure :=
  levelPointHaar_isHaar F G J.allPlaces (.inr v)

theorem volume (v : Global.FinitePlace F) : J.measure v (J.level v) = 1 :=
  levelPointHaar_volume F G J.allPlaces (.inr v) (J.level v).isOpen (J.compact v)

theorem rightInvariant [(Measure.haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    (v : Global.FinitePlace F) : (J.measure v).IsMulRightInvariant :=
  levelPointHaar_rightInvariant F G J.allPlaces (.inr v)

attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

theorem spectrum (hG : IsConnectedReductive G) (hc : CompactSpace (CanonicalQuotient F G))
    (μi : Measure (InfiniteAdelicGroupPoints F G)) [μi.IsHaarMeasure] (t : Finset (Global.FinitePlace F)) :
    Nonempty (TraceSpectrum hG J.level J.compact J.measure μi t) :=
  nonempty_traceSpectrum hG J.level J.compact J.measure μi t hc J.integral J.eventual
    (fun v _ => J.volume v)
end SpectralLevels
end General

section Division
variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A]
  [FiniteDimensional F A] {r : ℕ} {w w' : Global.FinitePlace F}
local notation "Gd" => divisionGroup (E := F) (A := A)

theorem IsTwoPlaceDivisionDatum.spectralLevels (h : IsTwoPlaceDivisionDatum A r w w') :
    Nonempty (SpectralLevels F Gd) := by
  obtain ⟨_, _, U, _, hc, hi, he, _⟩ := finiteAlgebraIntegralSplitTail F A r {w, w'}
    (fun v hv => Classical.choice (h.2.2.2.1 v (fun e => hv (by simp [e])) (fun e => hv (by simp [e]))))
  exact ⟨⟨U, hc, hi, he⟩⟩

variable {E : Type} [Field E] [NumberField E] [Algebra E F] [Algebra E A] [IsScalarTower E F A]
  [FiniteDimensional E A] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
local notation "Ge" => divisionGroup (E := E) (A := A)

/-- Group the division levels above each finite place of the real subfield. -/
def SpectralLevels.realBase (J : SpectralLevels F Gd) : SpectralLevels E Ge where
  level := divisionRealBaseLevel J.level
  compact := isCompact_divisionRealBaseLevel _ J.compact
  integral := isUniformlyIntegral_divisionRealBaseLevel _ J.integral
  eventual := eventually_mem_divisionRealBaseLevel _ J.eventual
end Division

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
local notation "G₀" => D.rationalUnitaryGroupScheme

theorem exists_unitarySpectralLevels [Algebra.IsCentral F A] :
    ∃ K : SpectralLevels ℚ G₀, ∀ q : Global.FinitePlace ℚ, IsDivisionGoodPlace D q →
      (K.level q).toSubgroup = unitaryGoodLevels D (.inr q) := by
  have h (q : Global.FinitePlace ℚ) : ∃ U : OpenSubgroup (PlaceGroupPoints ℚ G₀ (.inr q)),
      IsCompact (U : Set (PlaceGroupPoints ℚ G₀ (.inr q))) ∧
        (IsDivisionGoodPlace D q → U.toSubgroup = unitaryGoodLevels D (.inr q)) := by
    by_cases hq : IsDivisionGoodPlace D q
    · exact ⟨⟨unitaryGoodLevels D (.inr q), isOpen_unitaryGoodLevels D _⟩,
        isCompact_unitaryGoodLevels D hq, fun _ => rfl⟩
    · let _ := placeGroupPoints_totallyDisconnectedSpace ℚ G₀ q
      obtain ⟨U, hc, -⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
        (PlaceGroupPoints ℚ G₀ (.inr q))).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2
          Set.univ Filter.univ_mem
      exact ⟨U, hc, fun hg => (hq hg).elim⟩
  choose U hc hu using h
  refine ⟨⟨U, hc, ?_, ?_⟩, hu⟩
  · intro b
    filter_upwards [eventually_isDivisionGoodPlace D, isUniformlyIntegral_unitaryGoodLevels D b]
      with q hq hi
    intro k hk
    exact hi k (SetLike.ext_iff.mp (hu q hq) k |>.mp hk)
  · intro y
    filter_upwards [eventually_isDivisionGoodPlace D, eventually_atPlace_mem_unitaryGoodLevels D y]
      with q hq hy
    exact (SetLike.ext_iff.mp (hu q hq) _).mpr hy

end Langlands.Shimura.HarrisClozel
