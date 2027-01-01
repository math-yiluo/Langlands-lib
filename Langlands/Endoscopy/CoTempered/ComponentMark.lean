import Langlands.Endoscopy.CoTempered.ComponentStarRows

/-! # Realizing a component-tempered marked summand on the common field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
universe u g r i o t v k a l

set_option maxHeartbeats 2000000 in
/-- Construct the inducing parameters once, then realize every highly
non-tempered summand using the inclusion from the specified splitting. -/
def ComponentMarkStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) (_ : PacketCoordinates B) {x : Key K} (p : B.Presentation x),
    B.Presents x → x.G.CoTempered x.ψ → p.t = 1 →
    ∀ (N : p.Counts) (D : R.Splitting p N) {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
      {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
      {j : Fin p.t} {d : (B.packet p.residual).Occ} (X : ComponentStandardRow F p j d),
    ∃ Q : ComponentInducing X, ∀ s : N.Summand ((B.packet p.residual).label d),
      S.IsComponentHNT (N.label _ s) X.ρ 1 ⟨_, B.C.arthurPos (p.gl j)⟩ X.m
        ((B.packet X.y).label X.c) →
      ∃ Y : ComponentSelection R N Q s, ∀ v,
        Y.incl v = R.blockInd p Q.I.one Q.I.j ((B.packet p.residual).toSupport d)
          ((D ((B.packet p.residual).toSupport d)).inc s v)

end Langlands.Endoscopy.CoTempered
