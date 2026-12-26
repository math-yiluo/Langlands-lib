import Langlands.Endoscopy.CoTempered.MixedComponentSelectFamily

/-! # Maximality of each prefix of the mixed Jacquet word -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet MixedReplacement MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h

/-- After the initial string of length `m-1` and each of the following
single steps, one further application at the last exponent gives zero. -/
def MixedPrefixStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {dual : W → W} {hρ : dual C.ρ = C.ρ}
    {hg : dual c.X.block = c.X.block} {x y z d : Key K}
    (I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d),
    C.CaseC → ∀ j : ℕ, j ≤ (C.t-C.d)/2 →
    I.T.jac C.ρ (C.d+2*j) (JacquetWord.applyWord (I.T.jac C.ρ) C.d (C.m-1) j
      (atom (TableOcc.code I.swap.occ))) = 0 ∧
    I.run.N (C.d+2*j) (JacquetWord.applyWord I.run.N C.d (C.m-1) j (atom c.inducingClass)) = 0

#check MixedPrefixStatement
end Langlands.Endoscopy.CoTempered
