import Langlands.Endoscopy.GeometricTransfer.ArchNormTransfer
import Langlands.Endoscopy.GeometricTransfer.ArchProblem
import Langlands.Endoscopy.GeometricTransfer.ArchTraceOrbits

/-! # Supported transposition for a smooth matching problem -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem.Data
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean HaarLine
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {X : SmoothGroup F} {Y : SmoothTarget F} {U : Problem X Y}
  (D : Data U) {Idx : Type*} [Finite Idx] (p : Idx → rationalPoints (geometricGroup X.G))
  (hp : ∀ i, TwistedTrace.ClosedOrbit (geometricTwist X.α) (p i))

local notation "Src" => sourceOver U.D D.neutral X.V (converges U)
  (⋃ i, GeometricNorm.source X.α (p i))
local notation "Tgt" => stableOver Y.S Y.J.V (auxConverges Y) (transversals U)
  (⋃ i, GeometricNorm.target U.N (p i))
local notation "Aux" => stableAuxiliary Y.S Y.J.V (auxConverges Y) (transversals U)
  (⋃ i, GeometricNorm.target U.N (p i))

include hp in
theorem comp_mem (d : Tgt) : d.val.comp D.transfer ∈ Src :=
  GeometricNorm.comp_mem U.D.reductive U.D.finiteOrder Y.E.downstairs.isConnectedReductive
    Y.E.innerDown.finiteGeometricOuterOrder (geometricRepresentatives U.D.reductive U.D.finiteOrder)
    p hp D.transfer D.isTransfer D.continuous D.dense d

variable (dh : Measure (rationalPoints Y.H)) [dh.IsHaarMeasure]

/-- Transfer from the stable dual over the corresponding target classes. -/
def transferGeom : Tgt ⊗[ℂ] DualMes (rationalPoints Y.H) →ₗ[ℂ]
    Src ⊗[ℂ] DualMes (rationalPoints X.G) :=
  GeometricNorm.transferGeom (M := D.neutral) (h := converges U) (k := auxConverges Y)
    (R := reps U) U.D.reductive U.D.finiteOrder Y.E.downstairs.isConnectedReductive
    Y.E.innerDown.finiteGeometricOuterOrder (geometricRepresentatives U.D.reductive U.D.finiteOrder)
    p hp (sameRoots Y.E U.N (transversals U)) D.exists_match D.continuous D.dense dh

theorem transferGeom_pairing (d : Tgt ⊗[ℂ] DualMes (rationalPoints Y.H))
    (f : D.source.Q ⊗[ℂ] Mes (rationalPoints X.G)) :
    HaarLine.pairing (D := ↥Src) (V := D.source.Q) U.D.dg (D.source.pairMap Src)
      (D.transferGeom p hp dh d) f =
    HaarLine.pairing (D := ↥Tgt) (V := (target U).Q) dh ((target U).pairMap Tgt)
      d (Parameters.measuredTests D.transfer dh f) :=
  GeometricNorm.transferGeom_pairing (M := D.neutral) (h := converges U) (k := auxConverges Y)
    (R := reps U) U.D.reductive U.D.finiteOrder Y.E.downstairs.isConnectedReductive
    Y.E.innerDown.finiteGeometricOuterOrder (geometricRepresentatives U.D.reductive U.D.finiteOrder)
    p hp (sameRoots Y.E U.N (transversals U)) D.exists_match D.continuous D.dense dh d f

/-- The supported stable dual as a subspace of geometric auxiliary distributions. -/
def targetEquiv : Tgt ≃ₗ[ℂ] Aux :=
  (TraceClasses.iUnion Y.E.downstairs.isConnectedReductive Y.E.innerDown.finiteGeometricOuterOrder
    (fun i => GeometricNorm.targetClasses (p i) U.N U.D.finiteOrder
      Y.E.downstairs.isConnectedReductive Y.E.innerDown.finiteGeometricOuterOrder)).stableEquiv
    Y.S Y.J.V (auxConverges Y) (transversals U)

local instance auxAddCommGroup : AddCommGroup ↥Aux := Module.addCommMonoidToAddCommGroup ℂ

/-- Transfer from the stable part of the auxiliary geometric space. -/
def transferAuxiliary : Aux ⊗[ℂ] DualMes (rationalPoints Y.H) →ₗ[ℂ]
    Src ⊗[ℂ] DualMes (rationalPoints X.G) :=
  (D.transferGeom p hp dh).comp (withDualMes (V := ↥Tgt) (W := ↥Aux) dh dh
    (targetEquiv (U := U) p).symm.toLinearMap)

local notation "Up" => upstairs Y.S Y.J.V (auxConverges Y)
local notation "St" => stabilize Y.S Y.J.V (auxConverges Y) (transversals U)

/-- Any lift of a transferred test to the auxiliary invariant quotient gives
 the same value on stable distributions. -/
theorem transferAuxiliary_pairing (d : Aux ⊗[ℂ] DualMes (rationalPoints Y.H))
    (f : D.source.Q ⊗[ℂ] Mes (rationalPoints X.G)) (g : (Up).Q ⊗[ℂ] Mes (rationalPoints Y.H))
    (hg : D.transfer (testCoord U.D.dg D.source.Q f) = St (testCoord dh (Up).Q g)) :
    HaarLine.pairing (D := ↥Src) (V := D.source.Q) U.D.dg (D.source.pairMap Src)
      (D.transferAuxiliary p hp dh d) f =
    (distCoord dh Aux d).val.val (testCoord dh (Up).Q g) := by
  rw [transferAuxiliary, LinearMap.comp_apply, transferGeom_pairing]
  change (distCoord dh Tgt (withDualMes (V := ↥Tgt) (W := ↥Aux) dh dh
      (targetEquiv (U := U) p).symm.toLinearMap d)).val
    (testCoord dh (target U).Q (withMes U.D.dg dh D.transfer.toLinearMap f)) = _
  rw [withDualMes_coord, withMes_coord]
  change ((targetEquiv (U := U) p).symm (distCoord dh Aux d)).val (D.transfer _) = _
  rw [hg]
  exact congrArg (fun e : Aux => e.val.val (testCoord dh (Up).Q g))
    ((targetEquiv (U := U) p).apply_symm_apply (distCoord dh Aux d))

/-- Evaluation on a raw matching pair, with the determinant correction
on the auxiliary test and the target measure downstairs. -/
theorem transferAuxiliary_matches (d : Aux ⊗[ℂ] DualMes (rationalPoints Y.H))
    (f : X.tests) (g : (aux Y.S Y.J.V).tests) (hg : U.matches f (toAux Y.S Y.J.V g)) :
    HaarLine.pairing (D := ↥Src) (V := D.source.Q) U.D.dg (D.source.pairMap Src)
      (D.transferAuxiliary p hp dh d) (D.source.proj f ⊗ₜ[ℂ] vector U.D.dg) =
    (distCoord dh Aux d).val.val ((Up).proj (twistDet U.N • g)) := by
  have h : D.transfer (testCoord U.D.dg D.source.Q (D.source.proj f ⊗ₜ[ℂ] vector U.D.dg)) =
      St (testCoord dh (Up).Q ((Up).proj (twistDet U.N • g) ⊗ₜ[ℂ] vector dh)) := by
    simp [testCoord]
    exact (D.graph f g).mp hg
  rw [D.transferAuxiliary_pairing p hp dh d _ _ h]
  simp [testCoord]

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem.Data
