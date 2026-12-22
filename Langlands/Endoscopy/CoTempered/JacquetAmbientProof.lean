import Langlands.Endoscopy.CoTempered.JacquetAmbient

/-! # Recovering ambient characters and the marking from the packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open scoped Classical
universe u g r i o w t v k a l h

namespace JacquetAmbient
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {T : JacquetTable B W} {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}
    (A : JacquetAmbient c T D)

private abbrev lengthsAt (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (j : (B.P c.key).I) := B.C.arthurDim ((B.P c.key).block j)

private theorem family (s : c.parts) :
    TableOcc.param T.L (A.dual s) = ofFamily c.ambientName (lengthsAt c) := by
  unfold TableOcc.param ofFamily
  rw [← Multiset.map_univ_val_equiv A.index, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => A.label j

include A in
private theorem double :
    ofFamily c.ambientName (lengthsAt c) = c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b) := by
  have only (j : Fin c.pres.t) : j = c.T.j := by
    have h := c.T.one
    apply Fin.ext
    omega
  let _ : Unique {j // B.C.goodType (B.P c.key).group (c.pres.gl j)} :=
    ⟨⟨⟨c.T.j,A.same⟩⟩,fun j => Subtype.ext (only j.val)⟩
  rw [c.blocks.blocks, ofFamily, ← Multiset.map_univ_val_equiv c.pres.places,
    Multiset.map_map, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  congr 1
  · unfold ofFamily
    apply Multiset.map_congr rfl
    intro j _
    simp only [Function.comp_apply, StarPacketCase.ambientName, Equiv.symm_apply_apply,
      Sum.elim_inl, lengthsAt, c.pres.keeps]
  · refine Eq.trans (Multiset.map_congr rfl (g := fun _ => (c.X.block,c.X.D.b)) ?_) ?_
    · rintro ⟨j,b⟩ _
      simp only [Function.comp_apply, StarPacketCase.ambientName, Equiv.symm_apply_apply,
        Sum.elim_inr, lengthsAt, c.pres.inserts, only j.val, c.T.adim]
    · simp

private theorem param (s : c.parts) : TableOcc.param T.L (A.dual s) =
    c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b) := (A.family s).trans A.double

include A in
private theorem parity (b : W) (n m : ℕ)
    (hn : (b,n) ∈ ofFamily c.ambientName (lengthsAt c))
    (hm : (b,m) ∈ ofFamily c.ambientName (lengthsAt c)) : Even n ↔ Even m := by
  rw [A.double] at hn hm
  simp only [Multiset.mem_add, Multiset.mem_replicate, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, true_and, Prod.mk.injEq] at hn hm
  rcases hn with hn | ⟨rfl,rfl⟩ <;> rcases hm with hm | ⟨hb,he⟩
  · rw [Nat.even_iff, Nat.even_iff, c.lengthParity b n m hn hm]
  · rw [hb] at hn
    rw [he]
    exact (c.blocks.parity n hn).mp A.same
  · exact ((c.blocks.parity m hm).mp A.same).symm
  · rw [he]

include A in
private theorem overlap (j : (B.P c.key).I) :
    (B.P c.key).family.overlapCharacter D.I.dual (fun j => (A.row.weights j).classes)
      A.row.iso ((B.P c.key).family.centralRelations.mkQ (e j)) =
    correction (ofFamily c.ambientName (lengthsAt c)) (c.ambientName j) (lengthsAt c j) := by
  have mem (k) : (c.ambientName k, lengthsAt c k) ∈ ofFamily c.ambientName (lengthsAt c) := by
    rw [ofFamily]
    exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hp (k k') (he : D.basis (c.ambientName k) = D.basis (c.ambientName k')) :
      Even (lengthsAt c k) ↔ Even (lengthsAt c k') :=
    A.parity _ _ _ (mem k) (by rw [D.basis.injective he]; exact mem k')
  rw [overlapCharacter_eq_correction A.row.weights _ A.row.iso D.I.invol
    (fun j => D.basis (c.ambientName j)) A.fixed A.middle hp j,
    correction_ofFamily, correction_ofFamily]
  simp only [D.basis.injective.eq_iff, lengthsAt]
  congr!

private theorem gen (s : c.parts) (j : (B.P A.row.swap.original).I) :
    TableOcc.gen T.L (A.dual s) (T.L.label A.row.swap.original j).1
      (T.L.label A.row.swap.original j).2 =
    B.sign A.row.swap.original (A.dual s).occ (e j) := by
  apply TableOcc.gen_of_label
  intro k k' he
  exact congrArg (fun z => (B.packet A.row.swap.original).pairing (A.dual s).occ z)
    ((B.P A.row.swap.original).family.gen_eq (A.reads k k' he))

private theorem values (s : c.parts) (j : (B.P c.key).I) :
    T.system.cotValue (A.dual s) (c.ambientName j) (lengthsAt c j) =
    B.sign c.key (c.N.matchOcc ⟨c.y.1,s⟩) (e j) := by
  have g := A.gen s (A.index j)
  rw [A.label] at g
  have h := A.assigned.choose_spec.2 (A.assigned.choose.symm (c.N.matchOcc ⟨c.y.1,s⟩))
    ((B.P c.key).family.centralRelations.mkQ (e j))
  rw [Equiv.apply_symm_apply] at h
  change correction (TableOcc.param T.L (A.dual s)) _ _ * TableOcc.gen T.L (A.dual s) _ _ = _
  rw [A.family]
  refine Eq.trans ?_ h.symm
  exact congrArg₂ (fun x y : ℂ => x * y) (A.overlap j).symm
    (g.trans (congrArg (fun z => (B.packet A.row.swap.original).pairing (A.dual s).occ z)
      (A.generator j).symm))

private theorem correction_two (φ : Multiset (W × ℕ)) (a b : W) (n m : ℕ) :
    correction (φ + Multiset.replicate 2 (a,n)) b m = correction φ b m := by
  by_cases h : a = b
  · subst a
    rw [correction, correction, baseCount_add_pair, pow_add, neg_one_sq, mul_one]
  · simp [correction, baseCount, Ne.symm h]

private theorem restriction (s : c.parts) (b : W) (n : ℕ) (hm : (b,n) ∈ c.X.φ₀) :
    TableOcc.gen T.L (A.dual s) b n = TableOcc.gen T.L D.occ b n := by
  have hold := D.values c.lengthParity b n hm
  have hnew : T.system.cotValue (A.dual s) b n = c.X.p₀ b n := by
    rw [c.blocks.blocks, ofFamily] at hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
    have h := A.values s (c.pres.places (.inl j))
    simp only [StarPacketCase.ambientName, Equiv.symm_apply_apply, Sum.elim_inl,
      lengthsAt, c.pres.keeps] at h
    have r := c.mark.realizes.2 ⟨c.y.1,s⟩ (e j)
    rw [BlockProjection.pad_e] at r
    rw [h, c.blocks.values, c.mark.inducing]
    exact r
  change correction (TableOcc.param T.L (A.dual s)) b n * TableOcc.gen T.L (A.dual s) b n =
    _ at hnew
  rw [A.param, correction_two, hold] at hnew
  exact mul_left_cancel₀ (by unfold correction; split <;> simp) hnew

private theorem separate (s s' : c.parts)
    (he : ∀ b n, (b,n) ∈ c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b) →
      TableOcc.gen T.L (A.dual s) b n = TableOcc.gen T.L (A.dual s') b n) :
    s = s' := by
  have eq : (A.dual s).occ = (A.dual s').occ := by
    apply A.injective
    apply GoodFamily.addChar_ext
    intro j
    refine (A.gen s j).symm.trans (Eq.trans (he _ _ ?_) (A.gen s' j))
    rw [← A.param s, TableOcc.mem_param]
    exact ⟨j,rfl⟩
  exact eq_of_heq (Sigma.mk.inj (c.N.matchOcc.injective (A.assigned.choose.symm.injective eq))).2

omit [DecidableEq W] in
private theorem high (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) :
    c.highly c.y.2 := by
  have h := c.mark.hnt.isHighlyNonTempered
  have e := c.T.ambient
  rw [c.mark.ambient] at e
  have h' := congrArg (fun P : StarMember.{g,r,i,o} =>
    S.IsHighlyNonTempered (P.packet.label P.occ) c.mark.ρ c.X.D.factors.a c.X.D.factors.b
      c.mark.hnt.m₀ c.mark.hnt.τ₀) e
  have hh := h'.mp h
  change S.IsHighlyNonTempered ((B.packet c.key).label (c.N.matchOcc c.y)) _ _ _ _ _ at hh
  rw [c.N.preserves] at hh
  exact hh

private theorem value_eq {x y : StarMember.{g,r,i,o}} (e : x = y)
    {u : Option x.J} {v : Option y.J} (h : HEq u v) : x.value u = y.value v := by
  subst y
  rw [eq_of_heq h]

private theorem marked :
    c.X.D.ambientValue = T.system.cotValue (A.dual c.y.2) c.X.block c.X.D.b := by
  have h := value_eq c.T.ambient (v := starGenerator c.pres c.T.j) c.T.su
  rw [starGenerator, dite_eq_left A.same, c.mark.ambient] at h
  have v := A.values c.y.2 (c.pres.places (.inr (⟨c.T.j,A.same⟩,false)))
  simp only [StarPacketCase.ambientName, Equiv.symm_apply_apply, Sum.elim_inr, lengthsAt,
    c.pres.inserts, c.T.adim] at v
  exact h.trans v.symm

end JacquetAmbient

/-- Every ambient datum satisfies the six conclusions of `JacquetAmbient.Laws`. -/
theorem jacquetAmbient : JacquetAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,h} := by
  intro V _ _ K B J Λ S R W _ ok c T D A
  exact ⟨A.param, A.values, A.restriction, A.separate, JacquetAmbient.high c, A.marked⟩

end Langlands.Endoscopy.CoTempered
