import Langlands.Endoscopy.CoTempered.MixedAllCharts
import Langlands.Endoscopy.CoTempered.StarField

/-! # Catalog realizations of the twisted factors of the smaller mixed parameter -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllCatalog
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet MainDiagram
open MixedKeyRows MixedAllSource
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l uc ul m z
set_option maxHeartbeats 3600000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {H : StarPlace.{u,t} V}
    (M : StarFieldModels H B)

/-- The twist of each block in the side is realized by one conjugate-self-dual
character of the common Weil group. -/
def TwistAt (N : Multiset B.C.Block) (η : B.C.U →* ℂˣ) : Prop :=
  ∃ (χ : (weilSubgroup H.F H.E) →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ))),
    (∀ w, χ ((weilAction H.lift).c w) = (χ w)⁻¹) ∧
    ∀ b ∈ N, (⟨_,aClassOf (M.rep (B.C.twist η b))⟩ :
      Σ k, AClass nonarchimedean (weilSubgroup H.F H.E) k) =
      ⟨_, twistAClass χ hc (aClassOf (M.rep b))⟩

/-- Matching towards GL and charts for a listing of the actual twisted catalog
entries. The dimensions and representations in the list are fixed by the table. -/
structure Input (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    (R : MixedOperators.RowContext.{u,uc,ul} H.F H.E)
    (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality)
    {y : Key K} {N : Multiset B.C.Block} (q : B.Side y N) (b : Key K) : Prop where
  twist : TwistAt M N q.factor.eta
  toGL : ToGL D q.key
  charts : ∃ (n : ℕ) (e : Fin n → B.C.Block), Finset.univ.val.map e = (B.P q.key).blocks ∧
    MixedAllCharts.Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J
      (fun j => M.rep (e j)) q.key b
end

/-- Both ordered factors have common parity and are tempered away from at most
one block of Arthur dimension two, also after their respective twists. -/
def AllCatalogStatement : Prop :=
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {O : D.Operators} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} O S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} O S W ok}
    {I : MixedKeys.Names c} {X : MixedReplacement W} {P : MixedKeys.Pair c I X}
    (T : MixedAllMove.Data P) (M : StarFieldModels (c.X.D.factors.place c.T.base) B)
    (C : B.TensorCatalog M.rep) (line : W → C.T),
    (∀ z, C.shape (I.block z) = (line z.1, z.2)) →
    ∀ (R : MixedOperators.RowContext.{u,uc,ul} c.X.D.factors.F c.X.D.factors.E),
    R.lift = c.X.D.factors.lift →
    ∀ (J : B.Duality) (s : A (B.P P.y).I),
      let Q := D.choice P.y s
      let Q' := D.choice P.x (T.move s)
      (Q.pos.key.G = Q'.pos.key.G →
        Input.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} M hK R D J Q.pos Q'.pos.key →
        MixedAllCharts.Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Q.pos.key Q'.pos.key) ∧
      (Q.neg.key.G = Q'.neg.key.G →
        Input.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} M hK R D J Q.neg Q'.neg.key →
        MixedAllCharts.Side.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Q.neg.key Q'.neg.key)

end Langlands.Endoscopy.CoTempered.MixedAllCatalog
