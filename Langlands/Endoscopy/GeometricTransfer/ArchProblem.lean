import Langlands.Endoscopy.GeometricTransfer.ArchContinuousTransfer
import Langlands.Endoscopy.GeometricTransfer.AuxiliaryDiscriminant
import Langlands.Endoscopy.Transfer.ArchimedeanConstantTerm
import Langlands.Endoscopy.Transfer.ArchimedeanOrbitalProof
import Langlands.Endoscopy.Transfer.ArchimedeanMatchingProof

/-! # Quotient transfer for a smooth matching problem -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {X : SmoothGroup F} {Y : SmoothTarget F} (U : Problem X Y)

/-- Choose source representatives on all norm rows using archimedean finiteness. -/
def reps : ∀ δ : U.N.rows Y.E, U.N.Representatives Y.E δ.val :=
  (Transfer.Archimedean.matching X.G Y.H Y.J.G X.V Y.J.V X.α Y.θ Y.J.α U.N U.D Y.E Y.S).1.some

/-- Choose transversals on the full set of regular target indices. -/
def transversals : ∀ p : Regular Y.J.α, StableRepresentatives Y.J.α p :=
  (Transfer.Archimedean.matching X.G Y.H Y.J.G X.V Y.J.V X.α Y.θ Y.J.α U.N U.D Y.E Y.S).2.1.some

theorem converges : SourceConverges U.D X.V := source_converges U.D X.V orbitalIntegrals

theorem auxConverges (Y : SmoothTarget F) : StableConverges Y.S Y.J.V :=
  stable_converges Y.S Y.J.V orbitalIntegrals

/-- Data still needed for passage from a single matching problem to continuous transfer. -/
structure Data where
  neutral : Neutral U.D
  exists_match : ∀ f, ∃ g, U.matches f g
  dense : Dense (U.N.rows Y.E)
  continuous : ∀ g, Continuous (fun p => stable Y.S Y.J.V (auxConverges Y) (transversals U) p g)

variable {U} (D : Data U)
namespace Data

abbrev source := invariant U.D D.neutral X.V (converges U)

def target (U : Problem X Y) := stableSpace Y.S Y.J.V (auxConverges Y) (transversals U)

/-- The matching map with the connected source normalization and the projected
stable discriminant. -/
def transfer : D.source.Q →L[ℂ] (target U).Q :=
  continuousTransferOfRaw U.N U.D D.neutral Y.S X.V Y.J.V (converges U) (auxConverges Y)
    (reps U) (transversals U) U.b (sameRoots Y.E U.N (transversals U))
    D.exists_match D.continuous D.dense

theorem isTransfer : (ArchIntegrals.matching U.N U.D D.neutral Y.S X.V Y.J.V (converges U)
    (auxConverges Y) (reps U) (transversals U) U.b).IsTransfer D.transfer.toLinearMap :=
  continuousTransferOfRaw_isTransfer U.N U.D D.neutral Y.S X.V Y.J.V (converges U) (auxConverges Y)
    (reps U) (transversals U) U.b (sameRoots Y.E U.N (transversals U))
    D.exists_match D.continuous D.dense

/-- Raw matching is exactly the graph of the continuous map after the determinant change. -/
theorem graph (f : X.tests) (g : (aux Y.S Y.J.V).tests) :
    U.matches f (toAux Y.S Y.J.V g) ↔
      D.transfer (D.source.proj f) = (target U).proj (twistDet U.N • g) := by
  constructor
  · exact continuousTransferOfRaw_apply U.N U.D D.neutral Y.S X.V Y.J.V (converges U)
      (auxConverges Y) (reps U) (transversals U) U.b (sameRoots Y.E U.N (transversals U))
      D.exists_match D.continuous D.dense f g
  · intro h
    apply (matches_iff U.N U.D D.neutral Y.S X.V Y.J.V (converges U) (auxConverges Y)
      (reps U) (transversals U) U.b Transfer.Archimedean.matching U.law U.measures
      (sameRoots Y.E U.N (transversals U)) f g).mpr
    intro δ
    exact (congrArg ((target U).tests.eval δ.val) h.symm).trans (D.isTransfer f δ)

include D in
theorem hasMatch (f : X.tests) : ∃ g : (aux Y.S Y.J.V).tests, U.matches f (toAux Y.S Y.J.V g) := by
  obtain ⟨g, hg⟩ := D.exists_match f
  exact ⟨⟨g.val, (aux_eq Y.S Y.J.V).symm ▸ g.property⟩, hg⟩

/-- The same continuous map solves the matching problem for every choice of source
representatives. -/
theorem isTransfer_for (R : ∀ δ : U.N.rows Y.E, U.N.Representatives Y.E δ.val) :
    (ArchIntegrals.matching U.N U.D D.neutral Y.S X.V Y.J.V (converges U)
      (auxConverges Y) R (transversals U) U.b).IsTransfer D.transfer.toLinearMap := by
  intro f δ
  obtain ⟨g, hg⟩ := D.hasMatch f
  exact (congrArg ((target U).tests.eval δ.val) ((D.graph f g).mp hg)).trans
    (of_raw_match U.N U.D D.neutral Y.S X.V Y.J.V (converges U) (auxConverges Y)
      R (transversals U) U.b (sameRoots Y.E U.N (transversals U)) f g hg δ)

theorem unique (R : ∀ δ : U.N.rows Y.E, U.N.Representatives Y.E δ.val)
    (L : D.source.Q →L[ℂ] (target U).Q)
    (h : (ArchIntegrals.matching U.N U.D D.neutral Y.S X.V Y.J.V (converges U)
      (auxConverges Y) R (transversals U) U.b).IsTransfer L.toLinearMap) : L = D.transfer := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := D.source.proj_surjective x
  apply (determines U.N U.D D.neutral Y.S X.V Y.J.V (converges U)
    (auxConverges Y) R (transversals U) U.b D.continuous D.dense).eq_of_eval_eq
  exact fun δ => (h f δ).trans (D.isTransfer_for R f δ).symm

end Data
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
