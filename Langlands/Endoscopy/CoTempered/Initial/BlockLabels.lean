import Langlands.Endoscopy.CoTempered.Initial.Labels
import Langlands.Endoscopy.CoTempered.JacquetTarget

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix InitialOrdinary
open scoped Classical

universe u g r i o w t v k a l h
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {L : TableLabels B W}

namespace TemperedBlockLabels
variable {F : StarFactors.{u}} {y : Key K} {g₀ : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
    {e : StarCoordinates F y.G g₀} {basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)}
    (A : TemperedBlockLabels L basis y e)

include A in
theorem ofTrace (j : (B.P y).I) {b : IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)}
    {m n : ℕ+} (ρ : weilSubgroup F.F F.E →* ComplexGL m)
    (hs : (matrixObject ρ).IsIrreducible) (hl : matrixConstituents ρ = {b})
    (ht : ∀ w d, trace ((B.block y.G y.field_eq ((B.P y).block j)).val ((w,d),1)).val =
      trace (ρ (e.move w)).val * trace (GlobalGL.arthurHom n d).val) :
    basis (L.label y j).1 = b ∧ (L.label y j).2 = n.val := by
  have he (w : weilSubgroup F.F F.E) (d : SL₂) :
      trace (A.base j w).val * trace (GlobalGL.arthurHom (L.label y j).2.toPNat' d).val =
      trace (ρ w).val * trace (GlobalGL.arthurHom n d).val := by
    obtain ⟨v,rfl⟩ := e.move.surjective w
    rw [← A.trace_eq j v d 1,ht]
  obtain ⟨hx,hn⟩ := matchLabel (Function.Embedding.refl _) (x := basis (L.label y j).1) (y := b)
    (A.base j) ρ (A.simple j) hs (A.label j) hl m.pos he
  exact ⟨hx,(PNat.toPNat'_coe (A.pos j)).symm.trans (congrArg Subtype.val hn)⟩

include A in
theorem ofBlock (j : (B.P y).I) {m n : ℕ+} (X : WeilArthurBlock F.F F.E m n)
    (hd : ∀ d, X.φ.val (1,d) = 1)
    (ht : ∀ w d, trace ((B.block y.G y.field_eq ((B.P y).block j)).val ((w,d),1)).val =
      trace (X.A.val ((e.move w,1),d)).val) :
    basis (L.label y j).1 = X.base ∧ (L.label y j).2 = n.val := by
  apply A.ofTrace j (m := m) (n := n) (wdWeil (artinNorm F.F F.E) X.φ) X.simple X.singleton
  intro w d
  rw [ht,tensorTrace (n := n) _ _ d (X.tensor _ d)]
  let z := e.move w
  change trace (X.φ.val (z,1)).val * _ = trace (X.φ.val (z,(artinNorm F.F F.E).diagonal z)).val * _
  rw [show (z,(artinNorm F.F F.E).diagonal z) = (z,1) * (1,(artinNorm F.F F.E).diagonal z) by simp,
    map_mul,hd,mul_one]

include A in
theorem ofGL (j : (B.P y).I) (ha : F.a.val = 1)
    (ht : ∀ w d, trace ((B.block y.G y.field_eq ((B.P y).block j)).val ((w,d),1)).val =
      trace (F.gl.val ((e.move w,1),d)).val) {b : W} (hb : matrixConstituents F.ρ = {basis b}) :
    L.label y j = (b,F.b.val) := by
  have hm : basis (L.label y j).1 = basis b ∧ (L.label y j).2 = F.b.val := by
    apply A.ofTrace j (m := F.h) (n := F.b) F.ρ F.simpleρ hb
    intro w d
    refine (ht w d).trans ((tensorTrace (n := F.b) _ _ d (F.arthur (e.move w,1) d)).trans ?_)
    refine congrArg (fun z : ℂ => z * trace (GlobalGL.arthurHom F.b d).val) ?_
    refine (tensorTrace (n := F.a) _ _ 1 (F.deligne (e.move w) 1)).trans ?_
    simp [ha]
  exact Prod.ext (basis.injective hm.1) hm.2

end TemperedBlockLabels

variable {x : Key K} {q : B.Presentation x} {X : StarData.{u,g,r,i,o}}
  {U : StarKeyData X B q}

theorem JacquetTarget.labelsOfTrace (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} q L)
    (G : StarGoodBlocks U) (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.factors.F X.factors.E))
    (A : TemperedBlockLabels L basis Z.row.swap.original U.field₀)
    (ht : ∀ j w d,
      trace ((B.block q.residual.G q.residual.field_eq
        ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
      trace ((B.block q.residual.G q.residual.field_eq ((B.P q.residual).block j)).val ((w,1),d)).val) :
    ∀ j, basis (Z.label j) = (G.block j).base := by
  intro j
  exact (A.ofBlock (Z.index j) (G.block j) (G.trivialDeligne j) fun w d =>
    (ht j w d).trans (G.identifies j w 1 d)).1

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

set_option maxHeartbeats 700000 in
theorem StarPacketCase.ambientLabelsOfTrace (cat : BlockTraceCatalog B)
    (s : B.Swap c.key) (index : (B.P c.key).I ≃ (B.P s.original).I)
    (A : TemperedBlockLabels L c.blocks.basis s.original c.T.field)
    (ht : ∀ j w d,
      trace ((B.block c.key.G c.key.field_eq
        ((B.P s.original).block (index j))).val ((w,d),1)).val =
      trace ((B.block c.key.G c.key.field_eq ((B.P c.key).block j)).val ((w,1),d)).val) :
    ∀ j, L.label s.original (index j) =
      (c.ambientName j, B.C.arthurDim ((B.P c.key).block j)) := by
  intro j
  obtain ⟨i,rfl⟩ := c.pres.places.surjective j
  rcases i with i|⟨i,b⟩
  · have hm := A.ofBlock (index (c.pres.places (.inl i))) (c.blocks.block i)
      (c.blocks.trivialDeligne i)
    have hx : ∀ w d,
        trace ((B.block c.key.G c.key.field_eq
          ((B.P s.original).block (index (c.pres.places (.inl i))))).val ((w,d),1)).val =
        trace ((c.blocks.block i).A.val ((c.T.field.move w,1),d)).val := by
      intro w d
      obtain ⟨v,hv⟩ := c.T.field₀.move.surjective (c.T.field.move w)
      have hw : ground c.key.G w = ground c.pres.residual.G v := by
        apply c.T.base.injective
        rw [← c.T.field.agrees,← c.T.field₀.agrees,hv]
      refine (ht _ w d).trans ?_
      rw [c.pres.keeps]
      exact ((cat c.key c.pres.residual _ _).mp rfl w v hw 1 d).trans
        ((c.blocks.identifies i v 1 d).trans (by rw [hv]))
    obtain ⟨hb,hn⟩ := hm hx
    rw [c.pres.keeps,ambientName,Equiv.symm_apply_apply]
    exact Prod.ext (c.blocks.basis.injective (hb.trans (c.blocks.weil i).symm)) hn
  · have hi : i.val = c.T.j := by
      have h := c.T.one
      exact Fin.ext (by omega)
    rw [c.pres.inserts,hi,c.T.adim,ambientName,Equiv.symm_apply_apply]
    refine A.ofGL _ c.X.gl ?_ c.blocks.gl
    intro w d
    refine (ht _ w d).trans ?_
    rw [c.pres.inserts,hi]
    exact c.T.gl w 1 d

end Langlands.Endoscopy.CoTempered
