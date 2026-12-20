import Langlands.Endoscopy.Tempered.TableTraceStatement

/-! # Realizing the connected packet value on the sum of its occurrences -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification

universe u v w i g r o

/-- Each ordered factor admits a trace model with the packet's own Haar
measure, index and pairing at the Arthur element. -/
def FactorModelStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (P : ECR.Parameter.{u,v,w,i} B.C)
    (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P),
    Nonempty (TablePlace.FactorModel.{u,v,w,i,g,r,o,max o r} B P π (B.S.connectedValue P π))

end Langlands.Endoscopy.Tempered
