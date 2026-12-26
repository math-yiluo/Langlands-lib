import Langlands.Endoscopy.CoTempered.MixedKeys
import Langlands.Endoscopy.Classification.TensorCatalog

/-! # The occurrence map for the two smaller mixed keys -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllMove
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open scoped Classical
universe u g r i o w t v k a l m

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {I : MixedKeys.Names c} {D : MixedReplacement W} (P : MixedKeys.Pair c I D)

/-- Match the two added occurrences separately, even when a retained
occurrence has the same label. The component map pulls back along `index`. -/
structure Data where
  old : {j // B.C.goodType (B.P P.x).group (P.p.gl j)}
  new : {j // B.C.goodType (B.P P.y).group (P.q.gl j)}
  index : (B.P P.x).I ≃ (B.P P.y).I
  blocks : ∀ j, (B.P P.y).block (index j) = I.flip ((B.P P.x).block j)
  inserts : ∀ b, index (P.p.places (.inr (old,b))) = P.q.places (.inr (new,b))
  move : A (B.P P.y).I ≃+ A (B.P P.x).I
  apply : ∀ s j, move s j = s (index j)
  hG : (B.P P.x).group = (B.P P.y).group
  det : ∀ s, (B.P P.x).family.det (move s) = (B.P P.y).family.det s
  minus : ∀ s, ((B.P P.x).minus (move s)).map I.flip = (B.P P.y).minus s
  plus : ∀ s, ((B.P P.x).plus (move s)).map I.flip = (B.P P.y).plus s

variable {P}

theorem Data.coordinate (T : Data P) (j : (B.P P.x).I) : T.move (e (T.index j)) = e j := by
  funext k
  rw [T.apply]
  simp only [e, T.index.injective.eq_iff]

/-- The generator used by the marked GL flip. -/
theorem Data.generator (T : Data P) :
    T.move (e (P.q.places (.inr (T.new,false)))) = e (P.p.places (.inr (T.old,false))) := by
  rw [← T.inserts, T.coordinate]

/-- The occurrence identification and its determinant and splitting properties
under a catalog exchange preserving good type and total dimension. -/
def AllMoveStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {I : MixedKeys.Names c} {D : MixedReplacement W} (P : MixedKeys.Pair c I D),
    StandardRange B → B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
    (∀ b, B.C.goodType (B.P P.x).group b → B.C.goodType (B.P P.x).group (I.flip b)) →
    (∀ b, B.C.dim (I.flip b) = B.C.dim b) → Nonempty (Data P)

/-- Specialization to the exchange supplied by the tensor catalog. -/
theorem ofCatalog (h : AllMoveStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (P : MixedKeys.Pair c I D) (range : StandardRange B)
    (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    {F : Type m} [Group F] [TopologicalSpace F] {ρ : ∀ b, ARep nonarchimedean F (B.C.dim b)}
    (M : B.TensorCatalog ρ) (eq : I.flip = M.exchange) : Nonempty (Data P) :=
  h P range good (by rw [eq]; exact (M.exchangesAt _).good) (by rw [eq]; exact M.exchange_dim)

end Langlands.Endoscopy.CoTempered.MixedAllMove
