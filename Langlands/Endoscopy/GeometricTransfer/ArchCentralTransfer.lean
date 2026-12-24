import Langlands.Endoscopy.GeometricTransfer.ArchCentralPush
import Langlands.Endoscopy.GeometricTransfer.ArchJordan

/-! # Central translation of geometric transfer with dual Haar lines -/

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
namespace Central
open CentralTranslation (move)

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

/-- The transpose respects the prescribed sets of semisimple parts. -/
def Carries (L : I D M V h →L[ℂ] SI S W k T) (U : Set (rationalPoints H))
    (O : Set (rationalPoints G)) : Prop :=
  ∀ e ∈ stableOver S W k T U, e.comp L ∈ sourceOver D M V h O

variable {O : Set (rationalPoints G)} {U : Set (rationalPoints H)}
  {L : I D M V h →L[ℂ] SI S W k T}

def Carries.restrict (hL : Carries L U O) :
    stableOver S W k T U →ₗ[ℂ] sourceOver D M V h O where
  toFun e := ⟨e.val.comp L, hL _ e.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Jordan
variable (C : Parameters N E V W P Q)
variable (L)
  (ht : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E))
  {X : Set P} {Y : Set Q} (hX : X.Finite) (hY : Y.Finite) (hn : MapsTo C.norm Y X)

variable (hs : JordanParameter α C.src) (htg : JordanParameter θ C.tgt)
  (hO : ∀ s, TwistedSemisimple α s → (s ∈ O ↔ C.src s ∈ X))
  (hU : ∀ s, TwistedSemisimple θ s → (s ∈ U ↔ C.tgt s ∈ Y))

include ht hc hd hX hY hn hs htg hO hU in
theorem carries_of_parameters : Carries L U O := by
  intro e he
  exact (C.transferOver L ht hc hd hX hY hn hs htg hO hU ⟨e, he⟩).property

theorem restrict_eq_transferOver :
    (carries_of_parameters L C ht hc hd hX hY hn hs htg hO hU).restrict =
      C.transferOver L ht hc hd hX hY hn hs htg hO hU := rfl
end Jordan

namespace Compatible
variable {z : centralPoints G} {w : centralPoints J} {a : ℂˣ} (c : Compatible N b z w a)
  (hz : Aligned D.toMeasures z) (hw : Aligned S.toMeasures w)
  (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
  (hl : (matching N D M S V W h k R T b).IsTransfer L.toLinearMap)
  (hr : (matching N D M S V W h k R T b).Determines)
  (hL : Carries L U O)

include c hb hl hr in
theorem transpose (e : SI S W k T →L[ℂ] ℂ) :
    (e.comp (stablePullback S W k hd.target hw T).map).comp L =
      (a : ℂ) • (e.comp L).comp (invariantPullback D M V h hz).map := by
  apply ContinuousLinearMap.ext
  intro x
  change e (stableMap S W k hd.target hw T (L x)) = (a : ℂ) • e (L (invariantMap D M V h hz x))
  exact (congrArg e (c.transfer D M S V W h k hz hw T R hb hd L.toLinearMap hl hr x)).trans
    (map_smul e (a : ℂ) _)

include c hz hw hb hd hl hr hL in
theorem carries : Carries L (move (E.project w.val) U) (move z.val O) := by
  intro e he
  obtain ⟨d, heq⟩ := stablePush_surjective S W k hd.target hw T U ⟨e, he⟩
  have eq : d.val.comp (stablePullback S W k hd.target hw T).map = e := congrArg Subtype.val heq
  rw [← eq, c.transpose hz hw hb hd hl hr]
  exact Submodule.smul_mem _ _ (source_mem V z D M h (invariantPullback D M V h hz)
    (hL _ d.property))

theorem supported (e : stableOver S W k T U) :
    (c.carries hz hw hb hd hl hr hL).restrict (stablePush S W k hd.target hw T U e) =
      (a : ℂ) • sourcePush D M V h hz O (hL.restrict e) :=
  Subtype.ext (c.transpose hz hw hb hd hl hr e.val)

theorem measured (dh : Measure (rationalPoints H)) [dh.IsHaarMeasure]
    (e : stableOver S W k T U ⊗[ℂ] DualMes (rationalPoints H)) :
    withDualMes (V := ↥(sourceOver D M V h (move z.val O)))
      (W := ↥(stableOver S W k T (move (E.project w.val) U))) D.dg dh
      (c.carries hz hw hb hd hl hr hL).restrict
      (withDualMes (V := ↥(stableOver S W k T (move (E.project w.val) U)))
        (W := ↥(stableOver S W k T U)) dh dh (stablePush S W k hd.target hw T U) e) =
    (a : ℂ) • withDualMes (V := ↥(sourceOver D M V h (move z.val O)))
      (W := ↥(sourceOver D M V h O)) D.dg D.dg (sourcePush D M V h hz O)
      (withDualMes (V := ↥(sourceOver D M V h O)) (W := ↥(stableOver S W k T U))
        D.dg dh hL.restrict e) := by
  apply (distCoord D.dg (sourceOver D M V h (move z.val O))).injective
  rw [withDualMes_coord, withDualMes_coord, map_smul, withDualMes_coord, withDualMes_coord,
    c.supported hz hw hb hd hl hr hL]

end Compatible
end Central
end ArchIntegrals
end Langlands.Endoscopy.GeometricTransfer
