import Langlands.Shimura.Unitary.HarrisClozelRealBaseProduct

/-! # Regrouping restricted tests over the totally real subfield -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
open Langlands.Global.AdelicFunctoriality FiniteUnitary KottwitzLocal
open scoped Classical PlaceFactor
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "Inf" => InfiniteAdelicGroupPoints E Ge
local notation "regroupInf" => divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A)

/-- The product over a single finite place of the real subfield. -/
def divisionRealBaseProduct
    (fs : ∀ w : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F Gd (.inr w)))
    (v : Global.FinitePlace E) (x : PlaceGroupPoints E Ge (.inr v)) : ℂ :=
  ∏ w : FinitePlacesAbove F v, fs w.1 (divisionRealBaseFactors v x w)

omit [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F] in
/-- The restricted test on the CM group is the pullback of the regrouped test. -/
theorem restrictedTest_divisionRealBase
    (U : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F Gd (.inr w)))
    (s : Finset (Global.FinitePlace E)) (t : Finset (Global.FinitePlace F))
    (hst : ∀ w, w ∈ t ↔ w.under (𝓞 E) ∈ s) (φ : Inf → ℂ)
    (fs : ∀ w : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F Gd (.inr w)))
    (gs : ∀ v : Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E Ge (.inr v)))
    (hg : ∀ v ∈ s, ∀ x, gs v x = divisionRealBaseProduct fs v x) :
    L2Factorization.restrictedTest F Gd U (φ ∘ regroupInf) fs t =
      L2Factorization.restrictedTest E Ge (divisionRealBaseLevel U) φ gs s ∘ regroup := by
  funext x
  have hlev : (∀ w ∉ t, atPlace F Gd (.inr w) x ∈ U w) ↔
      ∀ v ∉ s, atPlace E Ge (.inr v) (regroup x) ∈ divisionRealBaseLevel U v := by
    constructor
    · intro h v hv
      rw [atPlace_mem_divisionRealBaseLevel]
      intro w
      exact h w.1 (by rw [hst, finitePlacesAbove_under v w]; exact hv)
    · intro h w hw
      exact (atPlace_mem_divisionRealBaseLevel U (w.under (𝓞 E)) x).mp
        (h _ (mt (hst w).mpr hw)) ⟨w, liesOver_under w⟩
  simp only [L2Factorization.restrictedTest, Function.comp_apply, Set.indicator, Set.mem_ofPred_eq,
    hlev, infinite_divisionRealBaseAdelicEquiv]
  split
  · congr 1
    have hmap : ∀ w ∈ t, w.under (𝓞 E) ∈ s := fun w hw => (hst w).mp hw
    rw [← Finset.prod_fiberwise_of_maps_to hmap]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [hg v hv, divisionRealBaseProduct]
    symm
    refine Finset.prod_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
    · intro w _
      exact Finset.mem_filter.mpr ⟨(hst w.1).mpr (by rw [finitePlacesAbove_under v w]; exact hv),
        finitePlacesAbove_under v w⟩
    · intro w hw
      have he := (Finset.mem_filter.mp hw).2
      subst v
      exact ⟨⟨w, liesOver_under w⟩, Finset.mem_univ _, rfl⟩
    · intro w _
      rw [divisionRealBaseFactors_atPlace]
  · rfl

variable {hCST : CentralSplitTorusCharacterStatement.{0}}
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG))
  (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
  (L : ∀ v, RealBaseFactor (divisionRealBaseSummand T D hd hT hs) v)
  (U : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F
    (divisionGroup (E := F) (A := A)) (.inr w)))
  (μp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A))))


variable {T hd hT hs L U μp μinf}

/-- Nonvanishing of the compression weight for a CM restricted product. -/
theorem RealBaseFactorization.compressionWeight_ne_zero_of_cm
    (W : RealBaseFactorization D T hd hT hs L U μp μinf)
    (s : Finset (Global.FinitePlace E)) (hsb : W.bad ⊆ s)
    (φ : Inf → ℂ) (hφ : Integrable φ μinf)
    (hop : IsTraceClass (integratedIsometricAction μinf W.σ W.norm W.meas φ hφ))
    (hn : operatorTrace (integratedIsometricAction μinf W.σ W.norm W.meas φ hφ ∘L W.J) ≠ 0)
    (t : Finset (Global.FinitePlace F)) (hst : ∀ w, w ∈ t ↔ w.under (𝓞 E) ∈ s)
    (fs : ∀ w : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F Gd (.inr w)))
    (hfs : ∀ v ∈ s, (L v).DetectsProduct (fun w => fs w))
    (f : AdelicGroupPoints F Gd → ℂ) (hf : Integrable f Measure.haar)
    (he : f = L2Factorization.restrictedTest F Gd U (φ ∘ regroupInf) fs t)
    (ht : IsTraceClass (canonicalIntegratedAction F Gd hG f hf ∘L
      (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap)) :
    letI := hT.1.2.1.completeSpace_coe
    compressionWeight hG (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap
        f hf T.toSubmodule ≠ 0 := by
  let _ := hT.1.2.1.completeSpace_coe
  choose! gs hgs using (show ∀ v ∈ s, ∃ g : SchwartzBruhat (PlaceGroupPoints E Ge (.inr v)),
    (L v).Detects g ∧ ∀ x, g x = divisionRealBaseProduct fs v x from hfs)
  exact W.compressionWeight_ne_zero s hsb φ hφ hop hn gs (fun v hv => (hgs v hv).1) f hf
    (he.trans (restrictedTest_divisionRealBase U s t hst φ fs gs fun v hv => (hgs v hv).2)) ht

end Langlands.Shimura.HarrisClozel
