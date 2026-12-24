import Langlands.Endoscopy.CoTempered.MixedAmbientFamily
import Langlands.Endoscopy.CoTempered.MixedKeys

/-! # The degrees of the positive keys at `0` and at `s₁` in case (c) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l uc ul n

namespace MixedAmbientFamily

/-- The degrees of the two positive keys of case (c) of AGIKMS §7.6 are those of a hatted
family and of the hatted family without its last member. Let `P` be a key pair for the
replacement `ψ̂'` of the case, with the presentation `P.p` of the key `P.x`, such that the
negative side of `P.x` at the flip `P.p.component P.p.flipAll` of the presentation is a
single block `b`. Let `Y` be a hatted family in the sense of `MixedMarkedSplit.Hatted`.
Then the total degree of `Y` is the degree of the positive key of `P.x` at `0`, and the
total degree of `Y` without its last member is the degree of the positive key of `P.x` at
the flip of the presentation. -/
def HattedDegreesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} (P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg))
    {b : B.C.Block}, (B.P P.x).minus (P.p.component P.p.flipAll) = {b} →
    ∀ {N : ℕ} {A : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) N}
      (Y : MixedSplit.Family c.X.D.factors.lift A (swapRep c.X.D.factors.gl)),
    MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y →
    ∑ j, Y.d j = (J.choice P.x 0).pos.key.G.degree ∧
      ∑ j : Fin Y.m, Y.d j.castSucc =
        (J.choice P.x (P.p.component P.p.flipAll)).pos.key.G.degree

section Local
open PacketTable

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}

/-- `HattedDegreesStatement` in the form of the degree hypotheses of
`HattedAmbientStatement`: for local inputs `L` of the key pair `P`, the total degree of a
hatted family `Y` is the degree of the positive key of `P.x` at `L.move 0`, and that of `Y`
without its last member is the degree of the positive key of `P.x` at `L.move L.s₁`. -/
theorem LocalInputs.hattedDegrees (hD : HattedDegreesStatement.{u,g,r,i,o,w,t,v,k,a,l})
    {I : MixedKeys.Names c} (P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg))
    (L : LocalInputs.{u,g,r,i,o,w,t,v,k,a,l,uc,ul,n} (J := J) (c := c) (y := P.y) (p := P.p))
    {N : ℕ} {A : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) N}
    (Y : MixedSplit.Family c.X.D.factors.lift A (swapRep c.X.D.factors.gl))
    (hY : MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg Y) :
    ∑ j, Y.d j = (J.choice P.x (L.move 0)).pos.key.G.degree ∧
      ∑ j : Fin Y.m, Y.d j.castSucc = (J.choice P.x (L.move L.s₁)).pos.key.G.degree := by
  rw [map_zero, LocalInputs.s₁, AddEquiv.apply_symm_apply]
  exact hD P L.minus Y hY

end Local

end MixedAmbientFamily

end Langlands.Endoscopy.CoTempered
