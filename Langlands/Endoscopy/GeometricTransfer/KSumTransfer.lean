import Langlands.Endoscopy.GeometricTransfer.KTranspose
import Langlands.Endoscopy.GeometricTransfer.ArchProductMatching

/-! # Summing the component transfers for one endoscopic datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open ArchIntegrals (StableConverges stable stableSpace SI)

variable {G H J : GroupScheme (Spec (CommRingCat.of ℝ))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {S : StableData E} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {k : StableConverges S W} {T : ∀ p : Regular φ, StableRepresentatives φ p}
open ArchOrbital

namespace Component
variable (c : Component α) {O : Set (rationalPoints G)} {U : Set (rationalPoints H)}
  {L : c.orbital.Q →L[ℂ] SI S W k T} (A : c.supportData O U L)

/-- Read the normalized matching from the support data. -/
def supportMatching : Matching c.orbital.tests (stableSpace S W k T).tests := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := c.lie
  let a : MatchingSupport c.D c.M c.V c.h O U L := A
  exact ArchIntegrals.matching a.N c.D c.M S c.V W c.h k a.R T a.b

theorem supportMatching_transfer : (c.supportMatching A).IsTransfer L.toLinearMap := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := c.lie
  let a : MatchingSupport c.D c.M c.V c.h O U L := A
  exact a.rows_match

end Component

variable {K : MW.KSpace} [Fintype K.family.Index] (C : Data K) (O : Set K.points)
  (U : Set (rationalPoints H)) (L : ∀ i, (C i).orbital.Q →L[ℂ] SI S W k T)
  (A : ∀ i, (C i).supportData (part O i) U (L i))

/-- Sum of the continuous transfers from the components. -/
def sumTests : I C →L[ℂ] SI S W k T :=
  Family.transfer (B := stableSpace S W k T) (fun i => (C i).orbital) measureFrame L

theorem sumTests_apply (x : I C) : sumTests C L x = ∑ i, L i (equiv C x i) :=
  Family.transfer_apply (B := stableSpace S W k T) (fun i => (C i).orbital) measureFrame L x

theorem sumTests_inject (i : K.family.Index) : (sumTests C L).comp (inject C i) = L i := by
  apply ContinuousLinearMap.ext
  exact Family.transfer_inject (B := stableSpace S W k T) (fun i => (C i).orbital) measureFrame L i

/-- The full matching with the intersection of the ambient-regular row sets. -/
def sumMatching : Matching (invariant C).tests (stableSpace S W k T).tests :=
  Family.matching (B := stableSpace S W k T) (fun i => (C i).orbital) measureFrame
    (fun i => (C i).supportMatching (A i))

theorem sumTests_isTransfer : (sumMatching C O U L A).IsTransfer (sumTests C L).toLinearMap :=
  Family.isTransfer (B := stableSpace S W k T) (fun i => (C i).orbital) measureFrame
    (fun i => (C i).supportMatching (A i)) L (fun i => (C i).supportMatching_transfer (A i))

/-- Recover the matching and parameter hypotheses after each component inclusion. -/
def sumSupport (i : K.family.Index) :
    (C i).supportData (part O i) U ((sumTests C L).comp (inject C i)) := by
  rw [sumTests_inject]
  exact A i

variable (hc : ∀ g, Continuous (fun p => stable S W k T p g))
  (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- The measured geometric transfer constructed directly from the component maps. -/
def sumGeom : ArchIntegrals.stableOver S W k T U ⊗[ℂ] HaarLine.DualMes (rationalPoints H) →ₗ[ℂ]
    geomOver C O ⊗[ℂ] DualMes C :=
  transferGeom C O U (sumTests C L) hc (sumSupport C O U L A) dh

set_option maxHeartbeats 800000 in
theorem sumGeom_pairing (d : ArchIntegrals.stableOver S W k T U ⊗[ℂ] HaarLine.DualMes (rationalPoints H))
    (f : I C ⊗[ℂ] Mes C) :
    pairing C (D := ↥(geomOver C O)) (V := I C) ((invariant C).pairMap (geomOver C O))
      (sumGeom C O U L A hc dh d) f =
    HaarLine.pairing (D := ↥(ArchIntegrals.stableOver S W k T U)) (V := SI S W k T) dh
      ((stableSpace S W k T).pairMap (ArchIntegrals.stableOver S W k T U)) d
      (measuredTests C (sumTests C L) dh f) :=
  transferGeom_pairing C O U (sumTests C L) hc (sumSupport C O U L A) dh d f

set_option maxHeartbeats 800000 in
theorem sumGeom_component (d : ArchIntegrals.stableOver S W k T U ⊗[ℂ] HaarLine.DualMes (rationalPoints H))
    (i : K.family.Index) (f : (C i).orbital.Q) :
    (split C O (distCoord C ↥(geomOver C O) (sumGeom C O U L A hc dh d)) i).val f =
    (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U) d).val (L i f) := by
  have he := transferGeom_coord C O U (sumTests C L) hc (sumSupport C O U L A) dh d
  refine (congrArg (fun e : geomOver C O => (split C O e i).val f) he).trans ?_
  exact congrArg (fun t : (C i).orbital.Q →L[ℂ] SI S W k T =>
    (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U) d).val (t f)) (sumTests_inject C L i)

end Langlands.Endoscopy.GeometricTransfer.KOrbital
