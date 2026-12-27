import Langlands.Endoscopy.Classification.LocalBlockTwist
import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.CoTempered.PairedExtension

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind CoTempered
universe u v w i g r o a l

/-- In a proper tempered presentation, test the residual parameter and every
principal endoscopic image of an individual block against the strictly smaller
tempered induction hypotheses. The block models use common Weil coordinates. -/
def TemperedBlockImageStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_ : B.BlockModels ρ)
    {x : Key K} (p : B.ProperInduction x),
    B.Presents x → x.G.Tempered x.ψ → B.Presents p.residual →
    (∀ y : Key K, y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR1 y) →
    (∀ y : Key K, y.G = p.residual.G → y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR2 y) →
    (p.residual.G.Smaller x.G ∧ p.residual.G.Tempered p.residual.ψ ∧ D.ECR2 p.residual) ∧
    ∀ j, B.C.dim (p.gl j) < x.G.degree ∧ TemperedA (ρ (p.gl j)) ∧
      ∀ y : Key K, TemperedA (B.block y.G y.field_eq (p.gl j)) ∧
        (PairedExtension.BlockImage B (p.gl j) y.G y.field_eq y.ψ →
          y.G.Smaller x.G ∧ y.G.Tempered y.ψ ∧ D.ECR1 y)

end Langlands.Endoscopy.Tempered
