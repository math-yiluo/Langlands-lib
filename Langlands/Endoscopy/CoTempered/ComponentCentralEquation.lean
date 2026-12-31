import Langlands.Endoscopy.CoTempered.ComponentStarRows

/-! # The central scalar equation with an empty inducing multisegment -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Parameter.GlobalGL StandardParameter Filter _root_.Topology
open scoped Classical
universe u g r i o t v k a l
set_option maxHeartbeats 5000000

/-- Keep the original inducing key as the standard tail and match the
pairings at the central summand. At Arthur length one this gives the
scalar equation even with a component-tempered tail. -/
def ComponentCentralEquationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}
    (Y : ComponentSelection R N Q s),
    BlockTraceCatalog B → X.y = p.residual → X.m = 0 → Q.I.F.b.val = 1 →
    SamePairing B x Y.z (N.matchOcc ⟨d,s⟩) Y.c →
    let ambient := B.sign x (N.matchOcc ⟨d,s⟩) (p.component p.flipAll)
    let residual := (StarMember.ofKey B Y.z Y.c).value Y.T.gen
    (∀ t, character (associatedArtinRep Q.I.F.ψ₀) t = character Q.I.F.φπ₀ t) ∧
      ambient = residual ∧ Langlands.Endoscopy.LocalFactor.ExtendsAtZero Q.I.F.ratio
        (if Even Q.I.F.b.val then ambient else ambient / residual)

end Langlands.Endoscopy.CoTempered
