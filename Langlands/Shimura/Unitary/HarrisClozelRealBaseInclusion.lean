import Langlands.Shimura.Unitary.HarrisClozelRealBaseTwist
import Langlands.Shimura.Unitary.HarrisClozelExchangeOccurrence

/-! # Local inclusions in the division group over the totally real field -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel
open scoped PlaceFactor
open FiniteUnitary KottwitzLocal

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "factors" => divisionRealBaseFactors (F := F) (A := A)

variable (v : Global.FinitePlace E)

/-- The factor indexed by `w` inside the regrouped local group at `v`. -/
def divisionRealBaseInclusion (w : FinitePlacesAbove F v) :
    PlaceGroupPoints F Gd (.inr w.1) →* PlaceGroupPoints E Ge (.inr v) :=
  (atPlace E Ge (.inr v)).toMonoidHom.comp
    ((regroup).toMulEquiv.toMonoidHom.comp (ofPlace F Gd (.inr w.1)))

local notation "incl" => divisionRealBaseInclusion (F := F) (A := A)

theorem divisionRealBaseFactors_inclusion (w u : FinitePlacesAbove F v)
    (x : PlaceGroupPoints F Gd (.inr w.1)) :
    factors v (incl v w x) u = atPlace F Gd (.inr u.1) (ofPlace F Gd (.inr w.1) x) :=
  divisionRealBaseFactors_atPlace v u _

/-- Including the local factor commutes with the adelic change of base. -/
theorem ofPlace_divisionRealBaseInclusion (w : FinitePlacesAbove F v)
    (x : PlaceGroupPoints F Gd (.inr w.1)) :
    ofPlace E Ge (.inr v) (incl v w x) = regroup (ofPlace F Gd (.inr w.1) x) := by
  apply ext_atPlace E Ge
  rintro (p | p)
  · have hi : infinite F Gd (ofPlace F Gd (.inr w.1) x) = 1 := by
      apply (InfiniteAdelicGroupPoints.completions F Gd).injective
      rw [map_one]
      funext u
      change InfiniteAdelicGroupPoints.atPlace F Gd u _ = 1
      rw [← atInfinitePlace_eq_atPlace_infinite]
      exact atPlace_ofPlace_of_ne F Gd _ _ (by simp) _
    rw [atPlace_ofPlace_of_ne E Ge _ _ (by simp)]
    change 1 = atInfinitePlace E Ge p _
    rw [atInfinitePlace_eq_atPlace_infinite, infinite_divisionRealBaseAdelicEquiv, hi,
      map_one, map_one]
  · by_cases hp : p = v
    · subst p
      rw [atPlace_ofPlace_same]
      rfl
    rw [atPlace_ofPlace_of_ne E Ge _ _ (by simpa using hp)]
    apply (factors p).injective
    rw [map_one]
    funext u
    have hu : u.1 ≠ w.1 := by
      intro h
      exact hp ((finitePlacesAbove_under p u).symm.trans
        ((congrArg (fun q : Global.FinitePlace F => q.under (𝓞 E)) h).trans
          (finitePlacesAbove_under v w)))
    rw [divisionRealBaseFactors_atPlace, atPlace_ofPlace_of_ne F Gd _ _ (by simpa using hu)]
    rfl

variable [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]

/-- The single CM factor at a nonsplit place, in local point coordinates. -/
def divisionRealBaseNonsplitChart (hv : ¬ IsSplitPlace E F v) :
    PlaceGroupPoints E Ge (.inr v) ≃ₜ* PlaceGroupPoints F Gd (.inr (placeAbove F v).1) :=
  (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := v.adicCompletion E)
    (Module.finBasis E A)).trans (nonsplitDivisionFactor v hv)

theorem divisionRealBaseNonsplitChart_symm (hv : ¬ IsSplitPlace E F v)
    (x : PlaceGroupPoints F Gd (.inr (placeAbove F v).1)) :
    (divisionRealBaseNonsplitChart (A := A) v hv).symm x = incl v (placeAbove F v) x := by
  apply (divisionRealBaseNonsplitChart (A := A) v hv).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  change x = factors v (incl v (placeAbove F v) x) (placeAbove F v)
  rw [divisionRealBaseFactors_inclusion, atPlace_ofPlace_same]

private def pairToTwo {X Y B : Type*} [Group X] [Group Y] [Group B]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    (b : X ≃ₜ* B) (c : Y ≃ₜ* X) : X × Y ≃ₜ* (Fin 2 → B) :=
  ContinuousMulEquiv.mk'
    ((Homeomorph.prodCongr b.toHomeomorph (c.trans b).toHomeomorph).trans
      (Homeomorph.finTwoArrow (X := B)).symm) (by
        intro x y
        funext i
        fin_cases i <;> simp [Homeomorph.finTwoArrow, finTwoArrowEquiv])

private theorem pairToTwo_twist {X Y B : Type*} [Group X] [Group Y] [Group B]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    (b : X ≃ₜ* B) (c : Y ≃ₜ* X) (x : X × Y) (i : Fin 2) :
    pairToTwo b c (exchangeTwistHom c x) i = pairToTwo b c x (finRotate 2 i) := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · rw [show finRotate 2 0 = 1 by decide]
    rfl
  · rw [show finRotate 2 1 = 0 by decide]
    change b (c (c.symm x.1)) = b x.1
    rw [c.apply_symm_apply]

variable [IsCMField F] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (w : Global.FinitePlace F) [hw : w.asIdeal.LiesOver v.asIdeal] (hv : IsSplitPlace E F v)
  {B : Type*} [Group B] [TopologicalSpace B]
  (b : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w) ≃ₜ* B)

/-- Split coordinates with the same chart on both factors after identification
by the local involution. -/
def divisionRealBaseSplitChart : PlaceGroupPoints E Ge (.inr v) ≃ₜ* (Fin 2 → B) :=
  ((FiniteAlgebraUnits.affinePointsContinuousEquiv (R := v.adicCompletion E)
    (Module.finBasis E A)).trans (splitFactorContinuousEquiv v w hv)).trans
      (pairToTwo b (divisionLocalInvolutionContinuous D w))

local notation "splitChart" => divisionRealBaseSplitChart v D w hv b

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
theorem divisionRealBaseSplitChart_zero (x : PlaceGroupPoints E Ge (.inr v)) :
    splitChart x 0 = b (factors v x ⟨w, hw⟩) := rfl

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
theorem divisionRealBaseSplitChart_one (x : PlaceGroupPoints E Ge (.inr v)) :
    splitChart x 1 = b (divisionLocalInvolutionContinuous D w
      (factors v x ⟨conjFinitePlace E w, conjPlace_liesOver_of_liesOver v w⟩)) := rfl

theorem exchangeFirst_divisionRealBaseSplitChart (x : B) :
    exchangeFirst splitChart x = incl v ⟨w, hw⟩ (b.symm x) := by
  apply (splitChart).injective
  rw [apply_exchangeFirst]
  funext i
  fin_cases i
  · change (Pi.mulSingle 0 x : Fin 2 → B) (0 : Fin 2) = splitChart (incl v ⟨w, hw⟩ (b.symm x)) 0
    rw [divisionRealBaseSplitChart_zero, divisionRealBaseFactors_inclusion,
      atPlace_ofPlace_same, b.apply_symm_apply]
    simp
  · change (Pi.mulSingle 0 x : Fin 2 → B) (1 : Fin 2) = splitChart (incl v ⟨w, hw⟩ (b.symm x)) 1
    have hne : conjFinitePlace E w ≠ w := (splitPlaceConjugatePair E F v hv w hw).1.symm
    rw [divisionRealBaseSplitChart_one, divisionRealBaseFactors_inclusion,
      atPlace_ofPlace_of_ne F Gd _ _ (by simpa using hne), map_one, map_one]
    simp

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]

theorem divisionRealBaseSplitChart_twist (x : PlaceGroupPoints E Ge (.inr v)) (i : Fin 2) :
    splitChart (divisionRealBaseLocalTwist D (.inr v) x) i = splitChart x (finRotate 2 i) := by
  let _ : Algebra.IsCentral F A := D.central
  let _ : Algebra ℚ (Adeles E) := ((algebraMap E (Adeles E)).comp (algebraMap ℚ E)).toAlgebra
  let a := FiniteAlgebraUnits.affinePointsContinuousEquiv (R := v.adicCompletion E)
    (Module.finBasis E A)
  let s := splitFactorContinuousEquiv (A := A) v w hv
  let c := divisionLocalInvolutionContinuous D w
  have ha : a (divisionRealBaseLocalTwist D (.inr v) x) = placeFactorTwist D v (a x) :=
    divisionRealBaseLocalTwist_units D (.inr v) x
  change pairToTwo b c (s (a _)) i = pairToTwo b c (s (a x)) (finRotate 2 i)
  rw [ha, show s (placeFactorTwist D v (a x)) = exchangeTwistHom c (s (a x)) from
    splitFactorContinuousEquiv_twist D v w hv (a x)]
  exact pairToTwo_twist b c (s (a x)) i

end Langlands.Shimura.HarrisClozel
