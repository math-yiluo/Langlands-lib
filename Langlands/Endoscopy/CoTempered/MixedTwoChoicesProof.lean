import Langlands.Endoscopy.CoTempered.MixedTwoChoices

/-! # Flipping the new component sign in a bounded pair induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset Finsupp
open scoped Classical
universe t v k i g r o w
namespace MixedTwoChoices

private theorem twist {ι : Type*} [Fintype ι] (F : GoodFamily ι) {α : Type*} [DecidableEq α]
    (f : ι → α) (hf : ∀ i j, F.iso.r i j → f i = f j) (a : α)
    {φ : Multiset α} (ha : a ∉ φ) (h : Finset.univ.val.map f = φ + replicate 2 a) :
    ∃ χ : AddChar F.Full ℂ, ∀ i, χ (F.gen i) = if f i = a then -1 else 1 := by
  let bit : α → ZMod 2 := fun c => if c = a then 1 else 0
  let L : Packet.A ι →ₗ[ZMod 2] ZMod 2 :=
    ∑ i, bit (f i) • LinearMap.proj (R := ZMod 2) (φ := fun _ : ι => ZMod 2) i
  have he (j : ι) : L (e j) = bit (f j) := by
    simp [L,LinearMap.sum_apply,e]
  have hz : L (z ι) = 0 := by
    have zero : (φ.map bit).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      simp [bit,ne_of_mem_of_not_mem hy ha]
    have eq : L (z ι) = ((Finset.univ.val.map f).map bit).sum := by
      simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
        smul_eq_mul,z,mul_one,map_map]
      rfl
    rw [eq,h,Multiset.map_add,Multiset.sum_add,zero,zero_add,map_replicate,sum_replicate,two_smul]
    simp [CharTwo.add_self_eq_zero]
  let q := F.centralRelations.liftQ L (F.descends L (fun i j hij => by rw [he,he,hf i j hij]) hz)
  refine ⟨parityCharacter.compAddMonoidHom q.toAddMonoidHom,fun i => ?_⟩
  change parityCharacter (L (e i)) = _
  rw [he]
  by_cases e : f i = a <;> simp [bit,e,parityCharacter]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {A : MixedTail.Scope T.spectrum} {b : W} {d : ℕ}
    {Y : InitialBounded.Segment A.spectrum b d} {σ : A.spectrum.Rep}
    {X : Key K} {U : Fiber T.L X}

private theorem nonzero (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep) :
    Y.A (atom σ.val.code) ≠ 0 := by
  intro h
  have full := Y.pair.full (atom σ.val.code)
  rw [h,_root_.map_zero] at full
  have left := Y.pair.left (atom σ.val.code)
  have lzero : Y.L (atom σ.val.code) = 0 :=
    le_zero_iff.mp (by rw [full]; exact le_self_add.trans le_add_self)
  rw [lzero,_root_.map_zero] at left
  exact single_ne_zero.mpr one_ne_zero (Y.faithful _ (le_zero_iff.mp (by rw [left]; exact le_add_self)))

private theorem recover (sep : ∀ φ, SeparatesAt A.spectrum.system φ)
    (τ : A.spectrum.Rep) (hp : τ.val.param T.L = σ.val.param T.L + replicate 2 (b,d))
    (hg : ∀ c n, (c,n) ∈ σ.val.param T.L → τ.val.gen T.L c n = σ.val.gen T.L c n) :
    Y.A (atom σ.val.code) τ.val.code ≠ 0 := by
  have size : 2 ≤ (τ.val.param T.L).count (b,d) := by simp [hp]
  obtain ⟨r,hr,le⟩ := Y.remove τ size
  have hn := Nat.ne_of_gt (single_le_iff.mp le)
  obtain ⟨u,hu,pu,gu⟩ := Y.source r hr _ hn
  have eq := A.spectrum.code.injective hu
  subst u
  have pe : A.spectrum.system.param r = σ.val.param T.L := add_right_cancel (pu.symm.trans hp)
  have he : r = σ := by
    apply sep (σ.val.param T.L) r σ pe rfl
    intro c n h
    exact (gu c n (pe.symm ▸ h)).symm.trans (hg c n h)
  subst r
  exact hn

private theorem sign (U : Fiber T.L X) (j : (B.packet X).Occ) (c : W) (n : ℕ)
    (h : (c,n) ∈ (U.occ j).param T.L) :
    ∃ i, T.L.label X i = (c,n) ∧ ∀ l,
      (U.occ l).gen T.L c n = (B.packet X).pairing l ((B.P X).family.gen i) := by
  obtain ⟨i,hi⟩ := (TableOcc.mem_param T.L).mp h
  change T.L.label X i = (c,n) at hi
  refine ⟨i,hi,fun l => ?_⟩
  have eq := TableOcc.gen_of_label T.L (z := U.occ l) (fun k k' e =>
    congrArg ((B.packet X).pairing l) ((B.P X).family.gen_eq (U.reads k k' e))) i
  change (U.occ l).gen T.L (T.L.label X i).1 (T.L.label X i).2 = _ at eq
  rw [hi] at eq
  exact eq

end MixedTwoChoices

set_option maxHeartbeats 2200000 in
theorem mixedTwoChoices : MixedTwoChoicesStatement.{t,v,k,i,g,r,o,w} := by
  intro V _ _ K B W _ T A b d Y σ X U j R sep ha hp hm hf surj
  have extra (l : (B.packet X).Occ) : (U.occ l).param T.L =
      σ.val.param T.L + replicate 2 (b,d) := hp
  have bound : Y.weight (A.spectrum.param σ + replicate 2 (b,d)) ≤ Y.cap := by
    change Y.weight (σ.val.param T.L + replicate 2 (b,d)) ≤ Y.cap
    rw [← hp]
    exact Y.bound ⟨U.occ j,hm j⟩
  have entry (u : TableIrr B) (hu : Y.A (atom σ.val.code) u ≠ 0) : ∃ l,
      (U.occ l).code = u ∧ ∀ c n, (c,n) ∈ σ.val.param T.L →
      (U.occ l).gen T.L c n = σ.val.gen T.L c n := by
    obtain ⟨τ,he,hp',hg⟩ := Y.source σ bound u hu
    obtain ⟨l,hl⟩ := R.fiber U j (hm j) τ.val τ.property (hp'.trans hp.symm)
    refine ⟨l,?_⟩
    rw [← hl]
    exact ⟨he,hg⟩
  obtain ⟨u,hu⟩ : ∃ u, Y.A (atom σ.val.code) u ≠ 0 := by
    by_contra! h
    exact MixedTwoChoices.nonzero Y σ (Finsupp.ext h)
  obtain ⟨l,rfl,gl⟩ := entry u hu
  obtain ⟨χ,hχ⟩ := MixedTwoChoices.twist (B.P X).family (T.L.label X) hf (b,d) ha hp
  obtain ⟨m,hm'⟩ := surj ((B.packet X).pairing l * χ)
  have twist (c : W) (n : ℕ) (h : (c,n) ∈ (U.occ j).param T.L) :
      (U.occ m).gen T.L c n = (U.occ l).gen T.L c n * (if (c,n) = (b,d) then -1 else 1) := by
    obtain ⟨i,hi,hi'⟩ := MixedTwoChoices.sign U j c n h
    rw [hi',hi',hm',AddChar.mul_apply,hχ,hi]
  have gm (c : W) (n : ℕ) (h : (c,n) ∈ σ.val.param T.L) :
      (U.occ m).gen T.L c n = σ.val.gen T.L c n := by
    have mem : (c,n) ∈ (U.occ j).param T.L := by rw [hp]; exact subset_add_left h
    rw [twist c n mem,gl c n h]
    simp only [ne_of_mem_of_not_mem h ha, ↓reduceIte,mul_one]
  have hv := MixedTwoChoices.recover (Y := Y) (σ := σ) sep ⟨U.occ m,hm m⟩ (extra m) gm
  change Y.A (atom σ.val.code) (U.occ m).code ≠ 0 at hv
  have mem : (b,d) ∈ (U.occ j).param T.L := by simp [hp]
  have minus : (U.occ l).gen T.L b d = -(U.occ m).gen T.L b d := by
    rw [twist b d mem]
    simp
  have signs (k : (B.packet X).Occ) : (U.occ k).gen T.L b d = 1 ∨ (U.occ k).gen T.L b d = -1 := by
    obtain ⟨i,_,hi⟩ := MixedTwoChoices.sign U j b d mem
    rw [hi]
    exact GoodFamily.addChar_sign _ _
  have ne : (U.occ l).code ≠ (U.occ m).code := by
    intro e
    have eq : U.occ l = U.occ m := T.spectrum.code.injective e
    rw [eq] at minus
    rcases signs m with h | h <;> rw [h] at minus <;> norm_num at minus
  have only (u : TableIrr B) (h : Y.A (atom σ.val.code) u ≠ 0) :
      u = (U.occ l).code ∨ u = (U.occ m).code := by
    obtain ⟨k,rfl,gk⟩ := entry u h
    have unique (i : (B.packet X).Occ)
        (gi : ∀ c n, (c,n) ∈ σ.val.param T.L → (U.occ i).gen T.L c n = σ.val.gen T.L c n)
        (eq : (U.occ k).gen T.L b d = (U.occ i).gen T.L b d) :
        (U.occ k).code = (U.occ i).code := by
      change A.spectrum.code ⟨U.occ k,hm k⟩ = A.spectrum.code ⟨U.occ i,hm i⟩
      apply congrArg A.spectrum.code
      apply sep _ ⟨U.occ k,hm k⟩ ⟨U.occ i,hm i⟩ (extra k) (extra i)
      intro c n hn
      rcases mem_add.mp hn with old | new
      · exact (gk c n old).trans (gi c n old).symm
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_mem_replicate new)
        exact eq
    apply Or.imp (unique l gl) (unique m gm)
    rw [minus]
    rcases signs k with hk | hk <;> rcases signs m with hm | hm <;> simp [hk,hm]
  refine ⟨l,m,ne,minus,?_⟩
  apply Finsupp.ext (α := TableIrr B)
  intro u
  change Y.A (atom σ.val.code) u = atom (U.occ l).code u + atom (U.occ m).code u
  have hle := Y.simple σ bound u
  change Y.A (atom σ.val.code) u ≤ 1 at hle
  by_cases e : u = (U.occ l).code
  · subst u
    have he : Y.A (atom σ.val.code) (U.occ l).code = 1 := by omega
    rw [he,atom,atom,single_eq_same,single_eq_of_ne ne,add_zero]
  by_cases e' : u = (U.occ m).code
  · subst u
    have he : Y.A (atom σ.val.code) (U.occ m).code = 1 := by omega
    rw [he,atom,atom,single_eq_same,single_eq_of_ne ne.symm,zero_add]
  have zero : Y.A (atom σ.val.code) u = 0 := Classical.byContradiction fun h => (only u h).elim e e'
  rw [zero,atom,atom,single_eq_of_ne e,single_eq_of_ne e',add_zero]

end Langlands.Endoscopy.CoTempered
