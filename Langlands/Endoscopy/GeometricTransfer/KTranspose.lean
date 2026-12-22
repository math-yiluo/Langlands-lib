import Langlands.Endoscopy.GeometricTransfer.KSupport
import Langlands.Endoscopy.GeometricTransfer.KMeasure
import Langlands.Endoscopy.GeometricTransfer.ArchJordan

/-! # Measured geometric transfer to real K-spaces -/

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

/-- Single-component matching and parameters over specified semisimple sets.
The two parameter spaces and finite supports may vary between components. -/
structure MatchingSupport [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (D : SourceData α) (M : ArchIntegrals.Neutral D)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (h : ArchIntegrals.SourceConverges D V) (O : Set (rationalPoints G))
    (U : Set (rationalPoints H)) (L : ArchIntegrals.I D M V h →L[ℂ] SI S W k T) where
  N : NormData α θ
  R : ∀ δ : N.rows E, N.Representatives E δ.val
  b : N.Pairs E → ℂˣ
  rows_match : (ArchIntegrals.matching N D M S V W h k R T b).IsTransfer L.toLinearMap
  dense : Dense (N.rows E)
  P : Type
  Q : Type
  [pn : NormedAddCommGroup P]
  [ps : NormedSpace ℝ P]
  [pf : FiniteDimensional ℝ P]
  [qn : NormedAddCommGroup Q]
  [qs : NormedSpace ℝ Q]
  [qf : FiniteDimensional ℝ Q]
  chart : ArchIntegrals.Parameters N E V W P Q
  source : JordanParameter α chart.src
  target : JordanParameter θ chart.tgt
  X : Set P
  Y : Set Q
  finiteX : X.Finite
  finiteY : Y.Finite
  maps : MapsTo chart.norm Y X
  src_mem : ∀ s, TwistedSemisimple α s → (s ∈ O ↔ chart.src s ∈ X)
  tgt_mem : ∀ s, TwistedSemisimple θ s → (s ∈ U ↔ chart.tgt s ∈ Y)

namespace Component
variable (c : Component α) (O : Set (rationalPoints G)) (U : Set (rationalPoints H))
  (L : c.orbital.Q →L[ℂ] SI S W k T)

/-- Component data using its given source normalization. -/
def supportData : Type 1 := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := c.lie
  exact MatchingSupport c.D c.M c.V c.h O U L

/-- Composition gives a component form of the required rational orbit support. -/
theorem comp_mem (hc : ∀ g, Continuous (fun p => stable S W k T p g))
    (A : c.supportData O U L) (d : ArchIntegrals.stableOver S W k T U) : d.val.comp L ∈ c.geomOver O := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := c.lie
  change MatchingSupport c.D c.M c.V c.h O U L at A
  let _ := A.pn
  let _ := A.ps
  let _ := A.pf
  let _ := A.qn
  let _ := A.qs
  let _ := A.qf
  exact (A.chart.transferOver L A.rows_match hc A.dense A.finiteX A.finiteY A.maps
    A.source A.target A.src_mem A.tgt_mem d).property

end Component

variable {K : MW.KSpace} (C : Data K) (O : Set K.points) (U : Set (rationalPoints H))
  (L : I C →L[ℂ] SI S W k T) (hc : ∀ g, Continuous (fun p => stable S W k T p g))
  (A : ∀ i, (C i).supportData (part O i) U (L.comp (inject C i)))

/-- Transfer on prescribed semisimple supports, in the chosen Haar coordinates. -/
def transferOver : ArchIntegrals.stableOver S W k T U →ₗ[ℂ] geomOver C O where
  toFun d := ⟨d.val.comp L, (mem_over C O _).mpr fun i =>
    (C i).comp_mem _ _ _ hc (A i) d⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

theorem transferOver_apply (d : ArchIntegrals.stableOver S W k T U) (x : I C) :
    (transferOver C O U L hc A d).val x = d.val (L x) := rfl

theorem transferOver_sum [Fintype K.family.Index] (d : ArchIntegrals.stableOver S W k T U) (x : I C) :
    ∑ i, d.val (L (inject C i (equiv C x i))) = (transferOver C O U L hc A d).val x :=
  sum_split C O (transferOver C O U L hc A d) x

include hc A in
theorem transferOver_empty (d : ArchIntegrals.stableOver S W k T U) (i : K.family.Index)
    (hi : part O i = ∅) (x : (C i).orbital.Q) : d.val (L (inject C i x)) = 0 := by
  exact congrArg (fun e : (C i).geomOver (part O i) => e.val x)
    (split_zero_of_empty C O i hi (transferOver C O U L hc A d))

variable (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- Transfer on tests tensored with the common Haar line. -/
def measuredTests : I C ⊗[ℂ] Mes C →ₗ[ℂ] SI S W k T ⊗[ℂ] HaarLine.Mes (rationalPoints H) :=
  (HaarLine.testCoord dh _).symm.toLinearMap.comp (L.toLinearMap.comp (testCoord C _).toLinearMap)

/-- Transfer of stable geometric distributions with the dual measure factors. -/
def transferGeom : ArchIntegrals.stableOver S W k T U ⊗[ℂ] HaarLine.DualMes (rationalPoints H) →ₗ[ℂ]
    geomOver C O ⊗[ℂ] DualMes C :=
  (distCoord C ↥(geomOver C O)).symm.toLinearMap.comp
    ((transferOver C O U L hc A).comp (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U)).toLinearMap)

theorem transferGeom_coord (d : ArchIntegrals.stableOver S W k T U ⊗[ℂ] HaarLine.DualMes (rationalPoints H)) :
    distCoord C ↥(geomOver C O) (transferGeom C O U L hc A dh d) =
      transferOver C O U L hc A (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U) d) :=
  (distCoord C ↥(geomOver C O)).apply_symm_apply _

theorem measuredTests_coord (f : I C ⊗[ℂ] Mes C) :
    HaarLine.testCoord dh (SI S W k T) (measuredTests C L dh f) = L (testCoord C (I C) f) :=
  (HaarLine.testCoord dh (SI S W k T)).apply_symm_apply _

set_option maxHeartbeats 800000 in
theorem transferGeom_pairing (d : ArchIntegrals.stableOver S W k T U ⊗[ℂ] HaarLine.DualMes (rationalPoints H))
    (f : I C ⊗[ℂ] Mes C) :
    pairing C (D := ↥(geomOver C O)) (V := I C) ((invariant C).pairMap (geomOver C O))
      (transferGeom C O U L hc A dh d) f =
    HaarLine.pairing (D := ↥(ArchIntegrals.stableOver S W k T U)) (V := SI S W k T) dh
      ((stableSpace S W k T).pairMap (ArchIntegrals.stableOver S W k T U)) d (measuredTests C L dh f) := by
  change (distCoord C ↥(geomOver C O) (transferGeom C O U L hc A dh d)).val (testCoord C (I C) f) =
    (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U) d).val
      (HaarLine.testCoord dh (SI S W k T) (measuredTests C L dh f))
  exact (congrArg (fun e : geomOver C O => e.val (testCoord C (I C) f))
    (transferGeom_coord C O U L hc A dh d)).trans
      (congrArg (fun x : SI S W k T => (HaarLine.distCoord dh ↥(ArchIntegrals.stableOver S W k T U) d).val x)
        (measuredTests_coord C L dh f).symm)

end Langlands.Endoscopy.GeometricTransfer.KOrbital
