import Langlands.Endoscopy.CoTempered.ComponentDuality
import Langlands.Endoscopy.CoTempered.StarInfinitesimal
import Langlands.Endoscopy.CoTempered.StarNormalization

/-! # The residual match and the value of the quotient on component rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.LocalFactor
universe u g r i o t v k l s

/-- The common cuspidal trace identifies infinitesimal parameters, either
directly at a tempered key or through the assigned Aubert permutation.
The value of the ratio is then determined by the Artin order difference. -/
def ComponentResidualMatchStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    (Q : ComponentInducing X) (D : B.Duality),
    (p.residual.G.Tempered p.residual.ψ ∨
      ∃ (I : InfinitesimalData.{t,v,k,s} B.C) (Z : B.AubertRow I p.residual), Z.Assigned D) →
    StarCuspidalTrace D F.P S F.E.segment →
    Q.I.F.ResidualMatch ∧ ∀ z, ExtendsAtZero Q.I.F.ratio z ↔ z = Q.I.F.orderSign

end Langlands.Endoscopy.CoTempered
