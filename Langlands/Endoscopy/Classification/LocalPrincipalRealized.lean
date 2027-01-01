import Langlands.Endoscopy.Classification.AubertPrincipalGeometry

/-! # Principal transfer for the measured packet model -/

namespace Langlands.Endoscopy.Classification.LocalSystem
open PacketTable
universe u v w i g r o a b d l

/-- Xu's principal compatibility for the normalized duality and the common
measured norm charts at the two packet keys. -/
def PrincipalRealizedStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {K : Option (Quadratic W)} {n : ℕ} (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} (L.transfer K) (U.source x h c).swap H)
    (M : (L.table K).Models) (Z : (L.transfer K).OrderedCuts x 0)
    (e : Z.rows.Relabel ((L.transfer K).packetRows x 0)),
    U.J = (L.table K).duality M → M.Induction x 0 Z.ambient → Y.PrincipalGeometry F Z e →
      (L.transfer K).PrincipalAubert x U.J Y.transport.inputTrace Y.cuts

end Langlands.Endoscopy.Classification.LocalSystem
