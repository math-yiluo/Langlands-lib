import Langlands.Ngo.Local.CameralPicard
import Langlands.Ngo.Local.LieColength
import Langlands.Ngo.Local.CameralNormalization.Proof
import Langlands.Ngo.Local.CameralArcProof
import Langlands.Ngo.LinearSpringer.BranchExtensionProof
import Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteTypeProof
import Langlands.GroupScheme.Loop.PicardKernelProof
import Langlands.Ngo.Local.CameralRankProof
import Langlands.Ngo.Local.LieDefectIndexProof

/-! # Comparison with the normalized cameral model -/

noncomputable section

universe u v z

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.IntegralModel

namespace Langlands.Ngo.Local

set_option maxHeartbeats 800000 in
/-- A uniform calculation of the Lie colength for normalized representatives
determines the dimension of every presentation of the source. -/
private theorem dim_of_normalized (ht : SmoothAffineGrassmannianFiniteTypeStatement.{u})
    {K : Type u} [Field K] {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    [Module.Finite (PowerSeries K) C] {X : Type u} [AddCommGroup X] {W : Type v} [Group W]
    (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor ρ τ)
    (hj : IsIso (Functor.whiskerLeft
      (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j))
    (hp : HasNormalizedPicard ρ τ G j hj) (δ : ℕ∞)
    (hδ : ∀ (H : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
      [IsAffine H.toGrp.X.left] [Smooth H.toGrp.X.hom]
      (d : affinePointFunctor H.toGrp ≅
        FixedWeil.pointFunctor (CommutativeAlgebra.NormalizedCover.action (LaurentSeries K) ρ) τ),
      haveI : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
      haveI : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
      lieColength (AffinePointComparison.map
        (normalizedComparison (LaurentSeries K) ρ τ j d)) = δ)
    (D : IndSchemePresentation (k := CommRingCat.of K) (grassmannian G.toGrp)) :
    D.dim = (↑δ : WithBot ℕ∞) := by
  obtain ⟨_, H, hAH, hSH, d, _, _, _, _, hq, _⟩ := hp
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  have hH : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨U, _⟩ := ht K H.toGrp hSH hH
  exact (PicardQuotient.dim_eq hq D U).trans (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) (hδ H d))

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Assemble the geometric quotient, the dimension calculation and the tame
identities from the kernel, presentation, rank and index theorems. -/
theorem cameralPicardOf (hk : PicardKernelStatement.{u})
    (ht : SmoothAffineGrassmannianFiniteTypeStatement.{u})
    (hr : CameralRankStatement.{u,v,z}) (hi : LieDefectIndexStatement.{u,v,z}) :
    CameralPicardStatement.{u,v,z} := by
  intro K _ _ I _ X Y _ _ _ _ _ _ P _ b hb a ha G hA hS j hj htangent
  have hG : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨hfin, hW⟩ := weylOrderUnit K I X Y P b hb
  obtain ⟨hC, hfree, -, het, -⟩ := CameralNormalization.cameralNormalization K I X Y P b hb a ha
  obtain ⟨hL, hindex⟩ := (hi K I X Y P b hb a ha).choose_spec
  have hp := @hasNormalizedPicard LinearSpringer.branchExtension hk K _ _
    (cameralAlgebra a) _ _ hC hfree het X _ _ _ P.weylGroup _ hfin hW
    (cameralAction a) (characterAction P) G hA hS j hj
  refine ⟨hC, hp, hL, ht K G.toGrp hS hG, ?_, ?_, ?_⟩
  · apply dim_of_normalized ht (cameralAction a) (characterAction P) G j hj hp
    intro H _ _ d
    have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
    exact lieColength_eq (G := G.toGrp) (H := H.toGrp) a j d htangent hW
  · intro H _ hSH d
    have hH : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
    refine ⟨ht K H.toGrp hSH hH, lieColength_eq (G := G.toGrp) (H := H.toGrp)
      a j d htangent hW, ?_⟩
    exact fun x hx h => hr K I X Y P b hb a ha x hx h H d
  · have hm := cameralMonodromyOfRegularArc K I X Y P b hb a ha
    refine ⟨hm.1, fun x hx => ?_⟩
    obtain ⟨h, -, htame, -, -, hgen⟩ := hm.2 x hx
    exact ⟨h, htame, hindex x hx h, hgen⟩

/-- The normalized model, Picard comparison and conductor formula on the
geometric disc. -/
theorem cameralPicard : CameralPicardStatement.{u,v,z} :=
  cameralPicardOf picardKernel smoothAffineGrassmannianFiniteType cameralRank lieDefectIndex

end Langlands.Ngo.Local
