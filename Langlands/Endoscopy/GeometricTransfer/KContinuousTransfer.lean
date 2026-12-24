import Langlands.Endoscopy.GeometricTransfer.ArchContinuousTransfer
import Langlands.Endoscopy.GeometricTransfer.KMatching
import Langlands.Endoscopy.GeometricTransfer.KSumTransfer

/-! # Continuity on common rows for real K-spaces -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer

namespace ArchOrbital.Family
universe u v w a b
variable {ι : Type} (A : ι → ArchOrbital.{u,v,w}) (m : HaarFrame.{u})
  {B : ArchOrbital.{u,v,w}} (M : ∀ i, Matching (A i).tests B.tests)

/-- One component's equations, restricted to the rows common to the family. -/
def commonMatching (i : ι) : Matching (A i).tests B.tests where
  regular := common A M
  coeff j := (M i).coeff (componentRow A M j i)

variable [Fintype ι] (L : (family A m).Q →ₗ[ℂ] B.Q) (ht : (matching A m M).IsTransfer L)

include ht in
theorem isTransfer_inject (i : ι) :
    (commonMatching A M i).IsTransfer (L.comp (inject A m i).toLinearMap) := by
  intro f j
  change B.tests.eval j.val (L (inject A m i ((A i).proj f))) = _
  rw [inject_proj]
  refine (ht _ j).trans ?_
  refine (row A m M j (Pi.single (M := fun i => (A i).tests.Test) i f)).trans ?_
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    rfl
  · intro k _ hki
    rw [Pi.single_eq_of_ne hki, map_zero]
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

variable (R : ∀ i, TestStages.{u,v,w,a} (A i)) (S : TestStages.{u,v,w,b} B)
  (hf : ∀ i, (R i).FinalTo B.Q) (hd : (matching A m M).Determines)

include ht S hf hd in
theorem continuous_transfer : Continuous L := by
  let T (i : ι) : (A i).Q →L[ℂ] B.Q :=
    ⟨L.comp (inject A m i).toLinearMap,
      (R i).continuous_transfer S (commonMatching A M i) (hf i) hd _
        (isTransfer_inject A m M L ht i)⟩
  apply (transfer (B := B) A m T).continuous.congr
  intro x
  rw [transfer_apply]
  have h := ContinuousLinearMap.sum_comp_single ℂ (fun i => (A i).Q)
    (equiv A m).symm.toContinuousLinearMap (equiv A m x)
  change ∑ i, L (inject A m i (equiv A m x i)) = L x
  rw [← map_sum]
  exact congrArg L (h.trans ((equiv A m).symm_apply_apply x))

end ArchOrbital.Family

namespace KOrbital
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ContDiff Manifold
open Transfer.Archimedean
open ArchIntegrals (StableConverges stable stableSpace SI)
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {G H J : GroupScheme (Spec (CommRingCat.of ℝ))}
  [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (S : StableData E) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p)

namespace Component
variable (c : Component α)

/-- The test stages of one real component in its rational chart. -/
def stages : ArchOrbital.TestStages.{0,0,0,0} c.orbital := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := c.lie
  let _ := rationalPoint_locallyCompactSpace ℝ G
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints G) 𝓘(ℝ, c.V)
  exact ArchIntegrals.invariantStages c.D c.M c.V c.h

theorem finalTo_stable : c.stages.FinalTo (SI S W k T) := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := c.lie
  let _ := rationalPoint_locallyCompactSpace ℝ G
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints G) 𝓘(ℝ, c.V)
  exact ArchIntegrals.finalTo_stable c.D c.M S c.V W c.h k T

end Component

attribute [local instance] indexFintype
variable {K : MW.KSpace} (C : Data K) (R : ∀ i, (C i).Rows E)

theorem continuous_transfer (L : I C →ₗ[ℂ] SI S W k T)
    (ht : (matching C S W k T R).IsTransfer L) (hd : (matching C S W k T R).Determines) :
    Continuous L := by
  let _ := rationalPoint_locallyCompactSpace ℝ J
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints J) 𝓘(ℝ, W)
  exact ArchOrbital.Family.continuous_transfer (B := stableSpace S W k T)
    (fun i => (C i).orbital) measureFrame (fun i => Component.matching S W k T (C i) (R i))
    L ht (fun i => (C i).stages) (ArchIntegrals.stableStages S W k T)
    (fun i => Component.finalTo_stable S W k T (C i)) hd

variable [IsAffineHom J.X.hom] (hd : ∀ i, Component.SameRoots T (C i) (R i))
  (he : ∀ i, Component.RawExists S W (C i) (R i))
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hr : Dense (regular C R))

include hd he hc hr in
theorem unique_continuous_transfer :
    ∃! L : I C →L[ℂ] SI S W k T, (matching C S W k T R).IsTransfer L.toLinearMap := by
  obtain ⟨L, ht, hu⟩ := unique_transfer S W k T C R hd he hc hr
  refine ⟨⟨L, continuous_transfer S W k T C R L ht (determines S W k T C R hc hr)⟩,
    ht, fun U hU => ?_⟩
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun (hu U.toLinearMap hU) x

/-- The common-row transfer on the whole K-space in fixed measures. -/
def continuousTransferOfRaw : I C →L[ℂ] SI S W k T :=
  (unique_continuous_transfer S W k T C R hd he hc hr).exists.choose

theorem continuousTransferOfRaw_isTransfer : (matching C S W k T R).IsTransfer
    (continuousTransferOfRaw S W k T C R hd he hc hr).toLinearMap :=
  (unique_continuous_transfer S W k T C R hd he hc hr).exists.choose_spec

theorem continuousTransferOfRaw_eq_sum (L : ∀ i, (C i).orbital.Q →L[ℂ] SI S W k T)
    (hL : ∀ i, (Component.matching S W k T (C i) (R i)).IsTransfer (L i).toLinearMap) :
    continuousTransferOfRaw S W k T C R hd he hc hr = sumTests C L := by
  apply (unique_continuous_transfer S W k T C R hd he hc hr).unique
  · exact continuousTransferOfRaw_isTransfer S W k T C R hd he hc hr
  · exact ArchOrbital.Family.isTransfer (B := stableSpace S W k T)
      (fun i => (C i).orbital) measureFrame (fun i => Component.matching S W k T (C i) (R i)) L hL

theorem continuousTransferOfRaw_inject (i : K.family.Index) :
    (Component.matching S W k T (C i) (R i)).IsTransfer
      ((continuousTransferOfRaw S W k T C R hd he hc hr).comp (inject C i)).toLinearMap := by
  let A := fun j => (C j).orbital
  let B := stableSpace S W k T
  let M := fun j => Component.matching S W k T (C j) (R j)
  let L := continuousTransferOfRaw S W k T C R hd he hc hr
  have hL := ArchOrbital.Family.isTransfer_inject (B := B) A measureFrame M L.toLinearMap
    (continuousTransferOfRaw_isTransfer S W k T C R hd he hc hr) i
  intro f δ
  obtain ⟨g, hg⟩ := Component.exists_matches S W k T (C i) (R i) (hd i) (he i) f
  have eq : L (inject C i ((A i).proj f)) = B.proj g := by
    apply (determines S W k T C R hc hr).eq_of_eval_eq
    intro j
    exact (hL f j).trans (hg (ArchOrbital.Family.componentRow (B := B) A M j i)).symm
  exact (congrArg (B.tests.eval δ.val) eq).trans (hg δ)

end KOrbital
end Langlands.Endoscopy.GeometricTransfer
