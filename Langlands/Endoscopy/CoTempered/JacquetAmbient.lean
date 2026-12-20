import Langlands.Endoscopy.CoTempered.JacquetPacketA
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # The summands in the same-type case of Lemma 7.1.3 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open scoped Classical
universe u g r i o w t v k a l h

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

namespace StarPacketCase

/-- Label the kept blocks by the inducing system and both inserted copies by the GL line. -/
def ambientName (j : (B.P c.key).I) : W :=
  Sum.elim c.blocks.label (fun _ => c.X.block) (c.pres.places.symm j)

/-- The actual summands over the specified inducing occurrence. -/
abbrev parts := c.N.Summand ((B.packet c.pres.residual).label c.y.1)

/-- Definition 6.4.1 with the standard module of the specified inducing member. -/
def highly (s : c.parts) : Prop :=
  S.IsHighlyNonTempered (c.N.label _ s) c.mark.ρ c.X.D.factors.a c.X.D.factors.b
    c.mark.hnt.m₀ c.mark.hnt.τ₀

end StarPacketCase

/-- The ambient counterpart of the inducing swap. The two assignments use
the same duality. The tempered labeling distinguishes the block classes,
allowing multiple indices for a class. -/
structure JacquetAmbient (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) where
  same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)
  row : B.AubertRow D.I c.key
  assigned : row.Assigned D.dual
  good : (B.P row.swap.original).bad = 0
  index : (B.P c.key).I ≃ (B.P row.swap.original).I
  label : ∀ j, T.L.label row.swap.original (index j) =
    (c.ambientName j, B.C.arthurDim ((B.P c.key).block j))
  reads : ∀ j k, T.L.label row.swap.original j = T.L.label row.swap.original k →
    (B.P row.swap.original).block j = (B.P row.swap.original).block k
  generator : ∀ j, row.swap.quotient ((B.P c.key).family.centralRelations.mkQ (e j)) =
    (B.P row.swap.original).family.centralRelations.mkQ (e (index j))
  fixed : ∀ j, D.I.dual (D.basis (c.ambientName j)) = D.basis (c.ambientName j)
  middle : ∀ j, ¬Even (B.C.arthurDim ((B.P c.key).block j)) →
    (row.weights j).middle = {D.basis (c.ambientName j)}
  injective : Function.Injective (B.packet row.swap.original).pairing

namespace JacquetAmbient
variable {c} {T : JacquetTable B W} {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}
    (A : JacquetAmbient c T D)

/-- The individual tempered occurrence assigned to the summand. -/
abbrev dual (s : c.parts) : TableOcc B :=
  ⟨A.row.swap.original, A.row.swap.tempered, A.good,
    A.assigned.choose.symm (c.N.matchOcc ⟨c.y.1,s⟩)⟩

/-- Packet and character computations for the summands of the induction. -/
structure Laws : Prop where
  param : ∀ s, TableOcc.param T.L (A.dual s) =
    c.X.φ₀ + Multiset.replicate 2 (c.X.block, c.X.D.b)
  values : ∀ s j, T.system.cotValue (A.dual s) (c.ambientName j)
    (B.C.arthurDim ((B.P c.key).block j)) = B.sign c.key (c.N.matchOcc ⟨c.y.1,s⟩) (e j)
  restrict : ∀ s b n, (b,n) ∈ c.X.φ₀ →
    TableOcc.gen T.L (A.dual s) b n = TableOcc.gen T.L D.occ b n
  separate : ∀ s s', (∀ b n, (b,n) ∈ c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b) →
    TableOcc.gen T.L (A.dual s) b n = TableOcc.gen T.L (A.dual s') b n) → s = s'
  hnt : c.highly c.y.2
  marked : c.X.D.ambientValue = T.system.cotValue (A.dual c.y.2) c.X.block c.X.D.b

/-- Use the original splitting, with its actual standard-module predicate. -/
def setting (H : A.Laws) : Setting.{w,max o t,o} T.system where
  φ₀ := c.X.φ₀
  b := c.X.block
  n := c.X.D.b
  n_pos := c.X.D.factors.b.property
  len_pos := fun _ h => c.blocks.length_pos h
  parity := fun n h => (c.blocks.parity n h).mp A.same
  σ₀ := D.occ
  param₀ := D.param
  p₀ := c.X.p₀
  pairing₀ := D.values c.lengthParity
  Summand := c.parts
  dual := A.dual
  param := H.param
  p := fun s => T.system.cotValue (A.dual s)
  pairing := by
    intro s b n _
    unfold DerivativeSystem.cotValue
    rw [show T.system.param (A.dual s) = _ from H.param s]
  restrict := H.restrict
  separate := H.separate
  IsHNT := c.highly

/-- Once the derivative inputs are established, the summand marked by
the packet case gives a marking for either Jacquet step. -/
def mark (H : A.Laws) (I : (A.setting H).Inputs) :
    JacquetMark.{u,g,r,i,o,w,max o t,o} T.system c.X D.occ :=
  ⟨A.setting H, I, c.y.2, H.hnt, rfl, rfl, rfl, rfl, H.marked⟩

end JacquetAmbient

/-- The pairing, restriction, separation and marking assertions at the actual
summands, before invoking any derivative computation. -/
def JacquetAmbientStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {T : JacquetTable B W} {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}
    (A : JacquetAmbient c T D), A.Laws

end Langlands.Endoscopy.CoTempered
