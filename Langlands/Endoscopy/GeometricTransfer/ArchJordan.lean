import Langlands.Endoscopy.GeometricTransfer.ArchSupport
import Langlands.Endoscopy.GeometricTransfer.ArchTranspose

/-! # Transfer over prescribed semisimple sets -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme HaarLine
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u

namespace ArchIntegrals

variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {N : NormData α θ}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : SourceData α} {M : Neutral D} {S : StableData E}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {h : SourceConverges D V} {k : StableConverges S W}
  {R : ∀ δ : N.rows E, N.Representatives E δ.val}
  {T : ∀ p : Regular φ, StableRepresentatives φ p} {b : N.Pairs E → ℂˣ}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

namespace Parameters
variable (C : Parameters N E V W P Q)
  {O : Set (rationalPoints G)} {U : Set (rationalPoints H)}

variable (L : I D M V h →L[ℂ] SI S W k T)
  (ht : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E))
  {X : Set P} {Y : Set Q} (hX : X.Finite) (hY : Y.Finite) (hn : MapsTo C.norm Y X)

variable (hs : JordanParameter α C.src) (htg : JordanParameter θ C.tgt)
  (hO : ∀ s, TwistedSemisimple α s → (s ∈ O ↔ C.src s ∈ X))
  (hU : ∀ s, TwistedSemisimple θ s → (s ∈ U ↔ C.tgt s ∈ Y))

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
include hs hO in
theorem sourceAt_eq_over : C.sourceAt M h X = sourceOver D M V h O := by
  exact congrArg (fun Z : Set (rationalPoints G) =>
    (invariant D M V h).geomAt (orbit α) Z) (hs.preimage hO)

omit [LocallyOfFiniteType G.X.hom] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
include hY htg hU in
theorem stableAt_eq_over : C.stableAt k T Y = stableOver S W k T U := by
  rw [C.stableAt_eq hY, stableOver, ← htg.preimage hU]
  rfl

/-- Transpose on actual semisimple supports. Only the target parameters in the
specified union must map into the set of prescribed source parameters. -/
def transferOver : stableOver S W k T U →ₗ[ℂ] sourceOver D M V h O where
  toFun d := ⟨d.val.comp L, by
    have hd' : d.val ∈ C.stableAt k T Y := by
      rw [C.stableAt_eq_over hY htg hU]
      exact d.property
    rw [← C.sourceAt_eq_over hs hO]
    exact (C.transferOn L ht hc hd hX hY hn ⟨d.val, hd'⟩).property⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

theorem transferOver_apply (d : stableOver S W k T U) (f : I D M V h) :
    (C.transferOver L ht hc hd hX hY hn hs htg hO hU d).val f = d.val (L f) := rfl

variable (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]

/-- Geometric transfer with the dual Haar line downstairs on the auxiliary side. -/
def measuredOver : stableOver S W k T U ⊗[ℂ] DualMes (rationalPoints H) →ₗ[ℂ]
    sourceOver D M V h O ⊗[ℂ] DualMes (rationalPoints G) :=
  withDualMes (V := ↥(sourceOver D M V h O)) (W := ↥(stableOver S W k T U)) D.dg dh
    (C.transferOver L ht hc hd hX hY hn hs htg hO hU)

theorem measuredOver_pairing (d : stableOver S W k T U ⊗[ℂ] DualMes (rationalPoints H))
    (f : I D M V h ⊗[ℂ] Mes (rationalPoints G)) :
    pairing (D := ↥(sourceOver D M V h O)) (V := I D M V h) D.dg
      ((invariant D M V h).pairMap (sourceOver D M V h O))
      (C.measuredOver L ht hc hd hX hY hn hs htg hO hU dh d) f =
    pairing (D := ↥(stableOver S W k T U)) (V := SI S W k T) dh
      ((stableSpace S W k T).pairMap (stableOver S W k T U)) d (measuredTests L dh f) := by
  change (distCoord D.dg (sourceOver D M V h O) (withDualMes
    (V := ↥(sourceOver D M V h O)) (W := ↥(stableOver S W k T U)) D.dg dh
    (C.transferOver L ht hc hd hX hY hn hs htg hO hU) d)).val (testCoord D.dg (I D M V h) f) =
    (distCoord dh (stableOver S W k T U) d).val
      (testCoord dh (SI S W k T) (withMes D.dg dh L.toLinearMap f))
  rw [withDualMes_coord, withMes_coord]
  rfl

end Parameters
end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
