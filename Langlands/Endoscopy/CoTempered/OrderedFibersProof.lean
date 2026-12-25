import Langlands.Endoscopy.CoTempered.OrderedFibers

/-! # Recovering connected labels from the full pairing -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Tempered
open Langlands.Aubert.Twisted
open scoped Classical
universe t v k i g r o a

namespace OrderedSwap
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {x : Key K}

/-- On the nonidentity coset the ratio of two extensions is constant.
A single point of disagreement forces the negative sign on that coset. -/
private theorem alternatives (hp : B.Paired x) (hb : B.PairingBijection x)
    {d : B.S.DetTwist (B.P x).group} (D : B.Action x d) (b c : (B.packet x).Occ)
    (h : ∀ s, s ∈ (B.P x).family.plus → B.sign x c s = B.sign x b s) :
    c = b ∨ c = D.perm b := by
  by_cases hcb : c = b
  · exact .inl hcb
  right
  have neq : ¬ ∀ s, B.sign x c s = B.sign x b s := by
    intro e
    apply hcb
    apply hb.1
    ext y
    obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective y
    exact e s
  obtain ⟨s, hs⟩ := not_forall.mp neq
  have one (y : A (B.P x).I) (hy : y ∉ (B.P x).family.plus) : (B.P x).family.det y = 1 := by
    have hn : (B.P x).family.det y ≠ 0 := fun e => hy (LinearMap.mem_ker.mpr e)
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hn
  have os := one s (fun hs' => hs (h _ hs'))
  have neg : B.sign x c s = - B.sign x b s := by
    rcases hp.2 c s with h₁ | h₁ <;> rcases hp.2 b s with h₂ | h₂ <;>
      simp only [h₁, h₂, neg_neg] at hs ⊢ <;> exact (hs trivial).elim
  have nz : B.sign x b s ≠ 0 := by
    rcases hp.2 b s with e | e <;> simp [e]
  apply hb.1
  ext y
  obtain ⟨z, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective y
  rw [D.weight]
  by_cases hz : z ∈ (B.P x).family.plus
  · rw [LinearMap.mem_ker.mp hz, AddChar.map_zero_eq_one, one_mul]
    exact h z hz
  have oz := one z hz
  have ez := h (s + z) (LinearMap.mem_ker.mpr (by rw [map_add, os, oz, CharTwo.add_self_eq_zero]))
  unfold PacketTable.sign at ez neg nz
  rw [map_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, neg, neg_mul] at ez
  rw [oz, show parityCharacter 1 = -1 by simp [parityCharacter], neg_one_mul]
  apply mul_left_cancel₀ nz
  rw [mul_neg, ← ez, neg_neg]

/-- Equality of models up to equivalence detects equality of the irreducible classes. -/
private theorem irr_eq {G : LocalGroup.{g}} {b c : G.Irr.{g,max g r}}
    (e : Nonempty ((G.model b).representation.Equiv (G.model c).representation)) : b = c := by
  obtain ⟨hb, eb⟩ := b.val.exists_eq.choose_spec
  obtain ⟨hc, ec⟩ := c.val.exists_eq.choose_spec
  exact Subtype.ext (eb.symm.trans
    (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hb hc).mpr e).trans ec))

private theorem fibers (I : Reflections B) (hp : B.Paired x)
    (hm : (B.packet x).MultiplicityFree) (hb : B.PairingBijection x) (ha : B.EvenAction x)
    (ho : Outer B x) : Fibers.{t,v,k,i,g,r,o,i,i} I x ho := by
  obtain ⟨χ,d,hχ,hd,⟨D⟩⟩ := ha ho.1
  have eq : χ = (I x ho).character := by
    ext z
    rw [hχ]
    split
    · next hz => rw [(I x ho).character_of_mem hz, Units.val_one]
    · next hz => rw [(I x ho).character_of_not_mem hz, Units.val_neg, Units.val_one]
  subst χ
  have tw (b c : (B.packet x).Occ) : c = D.perm b ↔
      Nonempty ((packetRep B x c).Equiv (twist (I x ho).character (packetRep B x b))) := by
    constructor
    · rintro rfl
      unfold packetRep
      rw [D.label]
      exact hd _
    · rintro ⟨f⟩
      obtain ⟨e⟩ := hd ((B.packet x).label b)
      apply hm
      rw [D.label]
      exact irr_eq (G := B.group x) ⟨f.trans e.symm⟩
  let F := (B.P x).family
  let H := F.plus.map F.centralRelations.mkQ
  let q := H.subtype.toAddMonoidHom
  have hq : Generic.PresentsConnected (B.P x) q := by
    refine ⟨fun _ _ e => Subtype.ext e, fun y => ⟨?_,?_⟩⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨s,hs,es⟩ := u.property
      exact ⟨s,fun _ => hs,es⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨_,s,hs (.inr ho.1),rfl⟩,rfl⟩
  let f := fun b => ((B.packet x).pairing b).compAddMonoidHom q
  let J := Set.range f
  let _ : Fintype J := Set.fintypeRange f
  let C : Generic.ConnectedLabels (B.packet x) J :=
    ⟨H, q, hq, fun b => ⟨f b,b,rfl⟩, Subtype.val, fun _ _ => rfl⟩
  refine ⟨hb,J,inferInstance,C,Subtype.val_injective,fun b => ⟨D.perm b,(tw b _).mp rfl⟩,?_⟩
  intro b c
  rw [← tw]
  constructor
  · intro e
    apply alternatives hp hb D b c
    intro s hs
    exact DFunLike.congr_fun (show f c = f b from congrArg Subtype.val e)
      ⟨F.centralRelations.mkQ s,s,hs,rfl⟩
  · rintro (rfl | rfl)
    · rfl
    apply Subtype.ext
    change f (D.perm b) = f b
    ext y
    obtain ⟨s,hs,es⟩ := (hq.2 (q y)).mp ⟨y,rfl⟩
    change (B.packet x).pairing (D.perm b) (q y) = (B.packet x).pairing b (q y)
    rw [← es, D.weight, LinearMap.mem_ker.mp (hs (.inr ho.1)), AddChar.map_zero_eq_one, one_mul]

/-- The degree cutoff leaves the determinant permutation on occurrences
unchanged after attaching the bound to its values. -/
private theorem cut_action {N : ℕ} (ha : B.EvenAction x) :
    (StarBounded.table B N).EvenAction x := by
  intro he
  obtain ⟨χ,d,hχ,hd,⟨D⟩⟩ := ha he
  refine ⟨χ,d,hχ,hd,⟨?_⟩⟩
  exact {
    perm := {
      toFun := fun b => ⟨D.perm b.val,b.property⟩
      invFun := fun b => ⟨D.perm.symm b.val,b.property⟩
      left_inv := fun b => Subtype.ext (D.perm.symm_apply_apply b.val)
      right_inv := fun b => Subtype.ext (D.perm.apply_symm_apply b.val) }
    label := fun b => D.label b.val
    weight := fun b => D.weight b.val }

end OrderedSwap

open OrderedSwap

theorem orderedFibers : OrderedFibersStatement.{t,v,k,i,g,r,o,a} := by
  refine ⟨fun _ I _ => fibers I, ?_⟩
  intro V _ _ L G ht hb K B x le temp ha
  have action : B.EvenAction x := cut_action ha
  refine ⟨action, fun I => fibers I ?_ ?_ ?_ action⟩
  · obtain ⟨H,rfl,φ⟩ := x
    have hp := (ht H le φ temp).1.1
    exact ⟨hp.1, fun j => hp.2 j.val⟩
  · obtain ⟨H,rfl,φ⟩ := x
    have hm := (ht H le φ temp).2.2.1.1
    exact fun _ _ e => Subtype.ext (hm (Subtype.ext e))
  · obtain ⟨H,rfl,φ⟩ := x
    obtain ⟨hi,hs⟩ := hb H le φ temp
    refine ⟨fun _ _ e => Subtype.ext (hi e), ?_⟩
    intro χ
    obtain ⟨j,e⟩ := hs χ
    exact ⟨⟨j,le⟩,e⟩

end Langlands.Endoscopy.CoTempered
