import Langlands.Shimura.Unitary.HarrisClozelAuxiliaryDetectingPair

/-! # Assembling local detecting pairs over the real subfield -/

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
open Langlands.JacquetLanglands ClozelPadicPlace Langlands.QuotientIntegration AlgebraInvolution
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
attribute [local instance] subgroupBorelSpace'

variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)] [IsCMField F]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : RealBaseAction D H)

/-- One matching pair at every finite place of the real subfield. -/
structure DetectingFamily where
  pair : ∀ v : Global.FinitePlace E, DetectingPair R v

namespace DetectingFamily
variable {R} (B : DetectingFamily R)

/-- Use only the entry at the place below `w`. -/
def division (w : Global.FinitePlace F) : SchwartzBruhat (PlaceGroupPoints F Gd (.inr w)) :=
  ⟨combineDivisionTests (fun v => (B.pair v).φ) w,
    (B.pair (w.under (𝓞 E))).matching.1 ⟨w, liesOver_under w⟩⟩

/-- Unit-side function on the local group. -/
def unitary (v : Global.FinitePlace E) :
    SchwartzBruhat (D.involution.baseChange (v.adicCompletion E)).unitary :=
  ⟨(B.pair v).f, (B.pair v).matching.2.1⟩

section
omit [IsCMField F]
theorem division_above (v : Global.FinitePlace E) (w : FinitePlacesAbove F v) :
    (B.division w.1 : _ → ℂ) = (B.pair v).φ w.1 :=
  combineDivisionTests_apply (fun u => (B.pair u).φ) v w

theorem matching (t : Finset (Global.FinitePlace ℚ)) :
    IsMatchingFiniteFamily D (fun v => (B.pair v).mD) (fun v => (B.pair v).mU) t
      (fun w => B.division w) (fun v => B.unitary v) :=
  isMatchingFiniteFamily_combineDivisionTests D (fun v => (B.pair v).φ) (fun v => (B.pair v).f)
    _ _ t (fun v _ => (B.pair v).matching)

theorem detects (v : Global.FinitePlace E) :
    (B.pair v).factor.DetectsProduct (fun w => B.division w) := by
  obtain ⟨f, hf, he⟩ := (B.pair v).detects
  refine ⟨f, hf, fun x => (he x).trans ?_⟩
  exact Finset.prod_congr rfl fun w _ => congrFun (B.division_above v w).symm _

end

open Langlands.Automorphic Langlands.Automorphic.Unramified.WeakInduction
open Langlands.Unramified Langlands.Correspondence
variable [CompactSpace (AdeleQuotient F)] {S : CuspidalOperatorRealization F r}
  {P : CuspidalSpectralPresentation.{0, 0} S} (a : AuxiliaryRegularPlace D P)
  (w : FinitePlacesAbove F a.v.1)

theorem regular (h : a.RegularAt R w (B.pair a.v.1)) :
    letI : w.1.asIdeal.LiesOver a.v.1.asIdeal := w.2
    HasSplitRegularSupport D a.q a.v w.1 a.split (a.chart w)
      (fun p => B.division p) (fun v => B.unitary v) :=
  h _ _ (B.division_above a.v.1) rfl

/-- Prescribe the division selector and the regularity pair independently. -/
theorem exists_prescribed (v₀ : Global.FinitePlace E) (hv : v₀ ≠ a.v.1)
    (p : FinitePlacesAbove F v₀) (c : DetectingPair R v₀) (d : DetectingPair R a.v.1)
    (hd : a.RegularAt R w d) (h : ∀ v, Nonempty (DetectingPair R v)) :
    ∃ B : DetectingFamily R, (B.division p.1 : _ → ℂ) = c.φ p.1 ∧ a.RegularAt R w (B.pair a.v.1) := by
  let B : DetectingFamily R := ⟨Function.update (Function.update (fun v => (h v).some) v₀ c) a.v.1 d⟩
  refine ⟨B, (B.division_above v₀ p).trans ?_, ?_⟩
  · rw [show B.pair v₀ = c by simp only [B, Function.update_of_ne hv, Function.update_self]]
  · rw [show B.pair a.v.1 = d by simp only [B, Function.update_self]]
    exact hd

end DetectingFamily
end Langlands.Shimura.HarrisClozel
