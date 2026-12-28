import Langlands.Endoscopy.CoTempered.InitialPrefix

/-! # Normalized Jacquet restriction on the residual tensor factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.SmoothRep Aubert.General InitialPrefix
open _root_.CategoryTheory
open scoped TensorProduct
universe g r h
set_option maxHeartbeats 1400000

/-- A cut whose radical lies entirely in the residual factor commutes with
attaching the earlier factors, with the normalized actions on both sides. -/
def InitialJacquetTensorStatement : Prop :=
  ∀ {X Y : Type g} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] [NonarchimedeanGroup X] [NonarchimedeanGroup Y]
    {G : Type h} [Group G] [TopologicalSpace G] (e : X ≃ₜ* G × Y)
    {V L : Subgroup X} {U M : Subgroup Y} (j : V ≃ₜ* U) (f : L ≃ₜ* G × M),
    (∀ v : V, e v = (1,(j v : Y))) → (∀ a : L, e a = ((f a).1,((f a).2 : Y))) →
    ∀ (hv : IsClosed (V : Set X)) (hu : IsClosed (U : Set Y))
      (hl : L ≤ Subgroup.normalizer (V : Set X)) (hm : M ≤ Subgroup.normalizer (U : Set Y))
      (ξ : SmoothRep.{0,h,r} ℂ G) (A : SmoothRep.{0,g,r} ℂ Y),
    ∃ i : (normalizedJacquetFunctor V L hv hl).obj ((pack e ξ).obj A) ≅
        (pack f ξ).obj ((normalizedJacquetFunctor U M hu hm).obj A),
      ∀ (x : ξ) (y : A), hom i.hom (Jacquet.Localization.mk ((pack e ξ).obj A).representation V 1
        (x ⊗ₜ y)) = x ⊗ₜ Jacquet.Localization.mk A.representation U 1 y

end Langlands.Endoscopy.CoTempered
