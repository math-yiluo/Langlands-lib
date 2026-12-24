import Langlands.Endoscopy.GeometricTransfer.ArchStageComplete
import Langlands.Endoscopy.GeometricTransfer.ArchIntegralContinuity
import Langlands.Endoscopy.GeometricTransfer.ArchStages
import Langlands.Endoscopy.GeometricTransfer.ArchRawMatching

/-! # Continuous transfer between the archimedean orbital quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

section Source
variable [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (h : SourceConverges D V)

/-- Fixed support stages of ordinary tests with continuous normalized orbital integrals. -/
def invariantStages : ArchOrbital.TestStages.{u,u,u,u} (invariant D M V h) := by
  let _ := rationalPoint_locallyCompactSpace F G
  let _ := rationalPoint_t2Space F G
  let A := ArchTest.source 𝓘(ℝ, V) (rationalPoints G)
  exact A.testStages measureFrame (source D M V h) (CompactExhaustion.choice _)
    (ArchTest.source_complete V (rationalPoints G))
    (continuous_source D M V h (ArchTest.source_complete V (rationalPoints G)))

end Source

section Target
variable [IsAffineHom H.X.hom] (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)

/-- Auxiliary tests with projected support and continuous stable orbital integrals. -/
def stableStages : ArchOrbital.TestStages.{u,u,u,u} (stableSpace S W k T) := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := rationalPoint_locallyCompactSpace F H
  let _ := rationalPoint_t2Space F H
  have hc := ArchTest.auxiliary_complete W E.includeCenter S.χ E.continuous_project
  exact (aux S W).testStages measureFrame (stable S W k T) (CompactExhaustion.choice _)
    hc (continuous_stable S W k hc T)

/-- Auxiliary tests before stable summation. -/
def individualStages : ArchOrbital.TestStages.{u,u,u,u} (upstairs S W k) := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := rationalPoint_locallyCompactSpace F H
  let _ := rationalPoint_t2Space F H
  have hc := ArchTest.auxiliary_complete W E.includeCenter S.χ E.continuous_project
  exact (aux S W).testStages measureFrame (individual S W k) (CompactExhaustion.choice _)
    hc (continuous_individual S W k hc)

end Target

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormData α θ)
  (D : SourceData α) (M : Neutral D) (S : StableData E)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (h : SourceConverges D V) (k : StableConverges S W)
  (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (T : ∀ p : Regular φ, StableRepresentatives φ p) (b : N.Pairs E → ℂˣ)
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem finalTo_stable : (invariantStages D M V h).FinalTo (SI S W k T) := by
  let _ := rationalPoint_locallyCompactSpace F G
  let _ := rationalPoint_t2Space F G
  let A := ArchTest.source 𝓘(ℝ, V) (rationalPoints G)
  let _ : Module ℝ (stableSpace S W k T).tests.Test := inferInstanceAs (Module ℝ (aux S W).tests)
  let _ : IsScalarTower ℝ ℂ (stableSpace S W k T).tests.Test :=
    inferInstanceAs (IsScalarTower ℝ ℂ (aux S W).tests)
  let _ : LocallyConvexSpace ℝ (stableSpace S W k T).tests.Test := (aux S W).locallyConvex
  exact A.finalTo_quotient (CompactExhaustion.choice _) measureFrame (source D M V h)
    (ArchTest.source_complete V (rationalPoints G))
    (continuous_source D M V h (ArchTest.source_complete V (rationalPoints G)))
    (stableSpace S W k T)

theorem continuous_transfer (hd : (matching N D M S V W h k R T b).Determines)
    (L : I D M V h →ₗ[ℂ] SI S W k T) (ht : (matching N D M S V W h k R T b).IsTransfer L) :
    Continuous L :=
  (invariantStages D M V h).continuous_transfer (stableStages S W k T)
    (matching N D M S V W h k R T b) (finalTo_stable D M S V W h k T) hd L ht

theorem unique_continuous_transfer (hex : (matching N D M S V W h k R T b).ExistsMatches)
    (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E)) :
    ∃! L : I D M V h →L[ℂ] SI S W k T, (matching N D M S V W h k R T b).IsTransfer L.toLinearMap :=
  (invariantStages D M V h).unique_continuous_transfer (stableStages S W k T)
    (matching N D M S V W h k R T b) (finalTo_stable D M S V W h k T)
    (determines N D M S V W h k R T b hc hd) hex

variable [IsAffineHom J.X.hom] (hd : SameRoots (E := E) N T)
  (hex : ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
    ∃ g : auxiliaryTests S W, Matches N D S b f g)
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hr : Dense (N.rows E))

/-- The fixed-measure transfer obtained from raw matches, with continuity. -/
def continuousTransferOfRaw : I D M V h →L[ℂ] SI S W k T :=
  ⟨transferOfRaw N D M S V W h k R T b hd hex hc hr,
    continuous_transfer N D M S V W h k R T b (determines N D M S V W h k R T b hc hr) _
      (transferOfRaw_isTransfer N D M S V W h k R T b hd hex hc hr)⟩

theorem continuousTransferOfRaw_isTransfer :
    (matching N D M S V W h k R T b).IsTransfer
      (continuousTransferOfRaw N D M S V W h k R T b hd hex hc hr).toLinearMap :=
  transferOfRaw_isTransfer N D M S V W h k R T b hd hex hc hr

theorem continuousTransferOfRaw_apply
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : (aux S W).tests)
    (hg : Matches N D S b f (toAux S W g)) :
    continuousTransferOfRaw N D M S V W h k R T b hd hex hc hr ((invariant D M V h).proj f) =
      (stableSpace S W k T).proj (twistDet N • g) :=
  transferOfRaw_apply N D M S V W h k R T b hd hex hc hr f g hg

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
