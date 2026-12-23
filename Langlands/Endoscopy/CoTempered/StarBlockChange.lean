import Langlands.Endoscopy.Classification.TensorCatalog

/-! # Shortening a good Deligne block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
universe u v k i g r o t

/-- The sign and the ordinary Weil determinant survive removal of two
Deligne dimensions. In degree two the old determinant is trivial. -/
def StarBlockChangeStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,r,o} K} {V : Type t} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.TensorCatalog ρ)
    (_A : PacketCoordinates B) (x : Key K) (b : B.C.Block),
    B.C.arthurDim b = 1 → B.C.goodType (B.P x).group b →
    ((M.shape b).2.1.val = 2 → K = none → ∀ w : x.G.Weil,
      ((B.block x.G x.field_eq b).val ((w,1),1)).val.det = 1) ∧
    ∀ c : B.C.Block, B.C.arthurDim c = 1 → (M.shape c).1 = (M.shape b).1 →
      (M.shape b).2.1.val = (M.shape c).2.1.val + 2 →
      B.C.goodType (B.P x).group c ∧ (K = none → ∀ w : x.G.Weil,
        ((B.block x.G x.field_eq c).val ((w,1),1)).val.det =
          ((B.block x.G x.field_eq b).val ((w,1),1)).val.det)

end Langlands.Endoscopy.CoTempered
