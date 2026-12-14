import Langlands.Shimura.Unitary.HarrisClozelRealBaseInclusion
import Langlands.Shimura.Unitary.HarrisClozelTwistedOccurrence
import Langlands.TraceFormula.IsotypicTrace.PlaceProduct
import Langlands.GroupScheme.AffinePointTotallyDisconnected

/-! # Twisted local factors of the regrouped division action -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

open NumberField Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.TraceFormula.RestrictedTensor
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel
open FiniteUnitary KottwitzLocal

attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)

/-- An irreducible strongly continuous unitary action over the real subfield
with a bounded invertible intertwiner for the regrouped division twist. -/
structure RealBaseAction where
  π : AdelicGroupPoints E Ge →* (H →L[ℂ] H)
  inner_map : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y
  continuous : ∀ x, Continuous fun a => π a x
  irreducible : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) →
    (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤
  T : H →L[ℂ] H
  bijective : Function.Bijective T
  intertwine : ∀ a x, T (π a x) = π (divisionRealBaseTwist D a) (T x)

namespace RealBaseAction

variable {D H} (R : RealBaseAction D H) (v : Global.FinitePlace E)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The original one-place occurrence, expressed in the regrouped action. -/
def OccursAt (w : Global.FinitePlace F) (ρ : Representation ℂ (PlaceGroupPoints F Gd (.inr w)) V) :
    Prop := ∃ J : V →ₗ[ℂ] H, J ≠ 0 ∧
      ∀ g x, J (ρ g x) = R.π (regroup (ofPlace F Gd (.inr w) g)) (J x)

theorem intertwine_ofPlace (g : PlaceGroupPoints E Ge (.inr v)) (x : H) :
    R.T (R.π (ofPlace E Ge (.inr v) g) x) =
      R.π (ofPlace E Ge (.inr v) (divisionRealBaseLocalTwist D (.inr v) g)) (R.T x) := by
  rw [R.intertwine, divisionRealBaseTwist_ofPlace]

variable [CompleteSpace H]

/-- The single local factor at a nonsplit place has an invertible intertwiner. -/
theorem nonsplit (hv : ¬ IsSplitPlace E F v)
    {ρ : Representation ℂ (PlaceGroupPoints F Gd (.inr (placeAbove F v).1)) V}
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (ho : R.OccursAt (placeAbove F v).1 ρ) :
    ∃ S : V ≃ₗ[ℂ] V, IsTwistedOccurrence R.π (ofPlace E Ge (.inr v))
      (divisionRealBaseLocalTwist D (.inr v))
      (ρ.comp (divisionRealBaseNonsplitChart (A := A) v hv).toMulEquiv.toMonoidHom) S := by
  let e := divisionRealBaseNonsplitChart (A := A) v hv
  obtain ⟨J, hJ, hj⟩ := ho
  refine exists_twistedOccurrence R.π _ _ R.inner_map R.irreducible R.T
    (fun x => (R.continuous x).comp (continuous_ofPlace E Ge _))
    (IsotypicTrace.exists_split E Ge v) (UnitaryOccurrence.isAdmissible_comp e ha)
    (UnitaryOccurrence.isIrreducible_comp e.toMulEquiv hi) J ?_ hJ R.bijective.1
    (R.intertwine_ofPlace v)
  intro g x
  change J (ρ (e g) x) = _
  rw [hj, ← ofPlace_divisionRealBaseInclusion v (placeAbove F v),
    ← divisionRealBaseNonsplitChart_symm v hv]
  exact congrArg (fun y => R.π (ofPlace E Ge (.inr v) y) (J x)) (e.symm_apply_apply g)

variable [IsCMField F] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  (w : Global.FinitePlace F) [hw : w.asIdeal.LiesOver v.asIdeal] (hv : IsSplitPlace E F v)
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  [T2Space B] [LocallyCompactSpace B] [TotallyDisconnectedSpace B]
  (b : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w) ≃ₜ* B)

local notation "splitChart" => divisionRealBaseSplitChart v D w hv b

/-- An occurrence at one of two split places gives the external square with
its permutation intertwiner, in any chart of that factor. -/
theorem split {ρ : Representation ℂ B V} (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (ho : R.OccursAt w (ρ.comp b.toMulEquiv.toMonoidHom)) :
    IsTwistedOccurrence R.π (ofPlace E Ge (.inr v)) (divisionRealBaseLocalTwist D (.inr v))
      (exchangeRep splitChart ρ)
      (PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm) := by
  obtain ⟨J, hJ, hj⟩ := ho
  have hinc (y : B) : ofPlace E Ge (.inr v) (exchangeFirst splitChart y) =
      regroup (ofPlace F Gd (.inr w) (b.symm y)) := by
    rw [exchangeFirst_divisionRealBaseSplitChart, ofPlace_divisionRealBaseInclusion]
  refine twistedOccurrence_exchangeRep R.π R.inner_map R.irreducible R.T splitChart _ _
    (divisionRealBaseSplitChart_twist v D w hv b) ?_ ?_ ha hi J ?_ hJ R.bijective.2
    (R.intertwine_ofPlace v)
  · intro x
    simp only [hinc]
    exact (R.continuous x).comp ((regroup).continuous.comp
      ((continuous_ofPlace F Gd _).comp b.symm.continuous))
  · intro a
    obtain ⟨g, rfl⟩ := (regroup).surjective a
    obtain ⟨y, c, rfl, hc⟩ := IsotypicTrace.exists_split F Gd w g
    refine ⟨b y, regroup c, ?_, fun z => ?_⟩
    · rw [hinc, b.symm_apply_apply, map_mul]
    · rw [hinc, ← map_mul, hc, map_mul]
  · intro y x
    have h : J (ρ (b (b.symm y)) x) = R.π (regroup (ofPlace F Gd (.inr w) (b.symm y))) (J x) :=
      hj (b.symm y) x
    rw [b.apply_symm_apply, ← hinc] at h
    exact h

end RealBaseAction
end Langlands.Shimura.HarrisClozel
