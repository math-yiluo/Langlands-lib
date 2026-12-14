import Langlands.Shimura.Unitary.HarrisClozelRealBaseOccurrence
import Langlands.Shimura.Unitary.HarrisClozelStableSummand
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # The stable division summand as an action over the real subfield -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  {hCST : CentralSplitTorusCharacterStatement.{0}}
  (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "L2d" => Lp ℂ 2 (canonicalMeasure F Gd)

/-- The canonical bounded action of the CM division group, regrouped over `E`. -/
def divisionRealBaseRightAction : AdelicGroupPoints E Ge →* (L2d →L[ℂ] L2d) :=
  (Rb F Gd hG).comp (regroup).symm.toMulEquiv.toMonoidHom

local notation "act" => divisionRealBaseRightAction (E := E) hG

theorem divisionRealBaseRightAction_inner (a : AdelicGroupPoints E Ge) (x y : L2d) :
    inner ℂ (act a x) (act a y) = inner ℂ x y := inner_Rb F Gd hG _ _ _

theorem divisionRealBaseRightAction_norm (a : AdelicGroupPoints E Ge) (x : L2d) :
    ‖act a x‖ = ‖x‖ := norm_Rb F Gd hG _ _

theorem divisionRealBaseRightAction_continuous (x : L2d) :
    Continuous fun a => act a x := (continuous_Rb F Gd hG x).comp (regroup).symm.continuous

variable {hG} (T : Subrepresentation (canonicalL2RightAction F
  (divisionGroup (E := F) (A := A)) hCST hG))

theorem divisionRealBaseRightAction_invariant (a : AdelicGroupPoints E Ge)
    (x : L2d) (hx : x ∈ T.toSubmodule) : act a x ∈ T.toSubmodule :=
  T.apply_mem_toSubmodule ((regroup).symm a) hx

theorem divisionRealBaseRightAction_irreducible (hT : IsClosedIrreducible T)
    (Q : Submodule ℂ L2d) (hq : Q ≤ T.toSubmodule) (hc : IsClosed (Q : Set L2d))
    (hi : ∀ a, ∀ x ∈ Q, act a x ∈ Q) : Q = ⊥ ∨ Q = T.toSubmodule := by
  refine hT.2.2 ⟨Q, fun g x hx => ?_⟩ hq hc
  have h : Rb F Gd hG ((regroup).symm (regroup g)) x ∈ Q := hi (regroup g) x hx
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

variable [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1)) (hd : D.IsDivision)
  (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)

local notation "U" => divisionCanonicalTwistIsometry D hd hG

/-- The stable summand carries the regrouped right action and the restriction
of the canonical twist on the full Hilbert space. -/
def divisionRealBaseSummand : RealBaseAction D T.toSubmodule := by
  have hU := twistImage_eq_of_uniqueClosedCopy D hd hT hs
  have : CompleteSpace T.toSubmodule := hT.1.2.1.completeSpace_coe
  let I : T.toSubmodule →L[ℂ] T.toSubmodule :=
    ((U).toContinuousLinearEquiv.toContinuousLinearMap.comp T.toSubmodule.subtypeL).codRestrict
      T.toSubmodule (fun x => hU.le ((mem_twistImage _).mpr ⟨x, x.2, rfl⟩))
  refine { π := IsotypicTrace.restrictAction act T.toSubmodule
              (divisionRealBaseRightAction_invariant (E := E) T)
           inner_map := IsotypicTrace.restrictAction_inner _ _ _
              (divisionRealBaseRightAction_inner (E := E) hG)
           continuous := fun x => (divisionRealBaseRightAction_continuous (E := E) hG x).subtype_mk _
           irreducible := IsotypicTrace.restrictAction_irreducible _ _ _
              (divisionRealBaseRightAction_irreducible (E := E) T hT.1)
           T := I
           bijective := ⟨fun x y h => Subtype.ext ((U).injective (congrArg (fun z : T.toSubmodule => (z : L2d)) h)), ?_⟩
           intertwine := ?_ }
  · intro y
    obtain ⟨x, hx, hxy⟩ := (mem_twistImage _).mp (hU.ge y.property)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · intro a x
    apply Subtype.ext
    change U (Rb F Gd hG ((regroup).symm a) x) =
      Rb F Gd hG ((regroup).symm (divisionRealBaseTwist D a)) (U x)
    have he : (regroup).symm (divisionRealBaseTwist D a) =
        divisionAdelicInvolutionContinuous D ((regroup).symm a) :=
      (regroup).symm_apply_apply _
    rw [he]
    exact divisionCanonicalTwistIsometry_rightAction D hd hG _ _

local notation "R" => divisionRealBaseSummand T D hd hT hs

theorem divisionRealBaseSummand_twist (x : T.toSubmodule) : ((R).T x : L2d) = U x := rfl

theorem divisionRealBaseSummand_norm (x : T.toSubmodule) : ‖(R).T x‖ = ‖x‖ := (U).norm_map x

/-- The local embeddings of the original summand give the CM occurrences
used to construct the regrouped local factors. -/
theorem divisionRealBaseSummand_occursAt (w : Global.FinitePlace F)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (PlaceGroupPoints F Gd (.inr w)) V} (hi : ρ.IsIrreducible)
    (f : ρ.IntertwiningMap (T.toRepresentation.comp (ofPlace F Gd (.inr w))))
    (hf : Function.Injective f) : (R).OccursAt w ρ := by
  refine ⟨f.toLinearMap, ?_, ?_⟩
  · let _ := hi
    have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (PlaceGroupPoints F Gd (.inr w))) ρ.asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    intro h
    exact hx (hf (show f.toLinearMap x = f.toLinearMap 0 by rw [h]; rfl))
  · intro g x
    apply Subtype.ext
    change (f (ρ g x) : L2d) =
      Rb F Gd hG ((regroup).symm (regroup (ofPlace F Gd (.inr w) g))) (f x)
    rw [ContinuousMulEquiv.symm_apply_apply, f.isIntertwining]
    rfl

end Langlands.Shimura.HarrisClozel
