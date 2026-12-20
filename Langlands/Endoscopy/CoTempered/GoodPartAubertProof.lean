import Langlands.Endoscopy.CoTempered.GoodPartAubert
import Langlands.Endoscopy.CoTempered.GoodPartProof

/-! # Reading a tempered induction through Aubert duality -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o l

private theorem one_sum {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (hn : ∀ i, ∃ n : ℕ, a i = n) (h : ∑ i, a i = 1) :
    ∃ i, a i = 1 ∧ ∀ k, k ≠ i → a k = 0 := by
  choose n he using hn
  simp_rw [he, ← Nat.cast_sum] at h
  have h₁ : ∑ i, n i = 1 := by exact_mod_cast h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁ ▸ one_ne_zero : ∑ i, n i ≠ 0)
  rw [← Finset.add_sum_erase _ n (Finset.mem_univ i)] at h₁
  refine ⟨i,by rw [he, show n i = 1 by omega, Nat.cast_one],?_⟩
  intro k hk
  have hle := Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le (n j))
    (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
  rw [he, show n k = 0 by omega, Nat.cast_zero]

theorem branching_source {M G A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {L : PairedPacket M A} {P : PairedPacket G C} {q : A →+ C} {I : M → G →₀ ℂ}
    (h : L.Branching P q I) (hp : P.MultiplicityFree)
    (hn : ∀ k j, ∃ n : ℕ, I (L.label k) (P.label j) = n) (j : P.Occ) :
    (∃! k, I (L.label k) (P.label j) ≠ 0) ∧
      ∀ k, I (L.label k) (P.label j) ≠ 0 → I (L.label k) (P.label j) = 1 ∧
        ∀ b, P.pairing j (q b) = L.pairing k b := by
  have hs (b : A) : ∑ k, L.pairing k b * I (L.label k) (P.label j) =
      P.pairing j (q b) := by
    have hw := congrArg (fun f : G →₀ ℂ => f (P.label j)) (h b)
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hw
    rw [hw, Fintype.sum_eq_single j]
    · simp
    intro k hk
    have hne : P.label k ≠ P.label j := fun e => hk (hp e)
    simp [hne]
  have hz : ∑ k, I (L.label k) (P.label j) = 1 := by
    simpa using hs 0
  obtain ⟨k,hk,hu⟩ := one_sum (fun k => hn k j) hz
  have only (m) (hm : I (L.label m) (P.label j) ≠ 0) : m = k := by
    by_contra ne
    exact hm (hu m ne)
  refine ⟨⟨k,hk.trans_ne one_ne_zero,only⟩,?_⟩
  intro m hm
  obtain rfl := only m hm
  refine ⟨hk,fun b => ?_⟩
  rw [← hs, Fintype.sum_eq_single m, hk, mul_one]
  exact fun n hne => by rw [hu n hne, mul_zero]

private def pullbackEquiv {A C : Type*} [AddCommGroup A] [AddCommGroup C] (q : A ≃+ C) :
    AddChar C ℂ ≃ AddChar A ℂ where
  toFun χ := χ.compAddMonoidHom q.toAddMonoidHom
  invFun χ := χ.compAddMonoidHom q.symm.toAddMonoidHom
  left_inv χ := by
    ext b
    exact congrArg χ (q.apply_symm_apply b)
  right_inv χ := by
    ext b
    exact congrArg χ (q.symm_apply_apply b)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    {R : InfinitesimalData.{u,v,w,l} B.C} {J : B.Duality}
    {X : B.AubertRow R x} {Y : B.AubertRow R y}

private theorem old_free (X : B.AubertRow R x) (h : B.TemperedSubset X.swap.original) :
    X.swap.old.MultiplicityFree := by
  intro a b he
  apply h.2.1.injective
  apply Subtype.ext
  have aux {s t : B.C.G} (e : s = t) {v w : B.S.Irr s}
      (hv : (e ▸ v : B.S.Irr t) = (e ▸ w : B.S.Irr t)) : v = w := by
    subst t
    exact hv
  exact aux (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
    (v := (B.packet X.swap.original).label a) (w := (B.packet X.swap.original).label b) he

theorem assigned_bijection (h : X.Assigned J) (hp : B.PairingBijection X.swap.original) :
    B.PairingBijection x := by
  obtain ⟨f,_,hf⟩ := h
  have he : ((B.packet x).pairing ∘ f) = (X.packet J).pairing := by
    funext j
    exact AddChar.ext _ _ (hf j)
  have hb : Function.Bijective ((B.packet x).pairing ∘ f) := by
    rw [he]
    let χ := (B.P x).family.overlapCharacter R.dual (fun j => (X.weights j).classes) X.iso
    exact (Equiv.mulLeft χ).bijective.comp ((pullbackEquiv X.swap.quotient).bijective.comp hp)
  exact (Function.Bijective.of_comp_iff _ f.bijective).mp hb

private theorem correction (X : B.AubertRow R x) (Y : B.AubertRow R y)
    (h : DeletesBad B x y) (s : (B.P x).I) (t : (B.P y).I)
    (hst : (B.P x).block s = (B.P y).block t) :
    (B.P x).family.overlapCharacter R.dual (fun j => (X.weights j).classes) X.iso
        ((B.P x).family.gen s) =
    (B.P y).family.overlapCharacter R.dual (fun j => (Y.weights j).classes) Y.iso
        ((B.P y).family.gen t) := by
  obtain ⟨f,hf⟩ := h.reindex
  have hs : ∑ j, (X.weights j).classes = ∑ j, (Y.weights j).classes := by
    rw [← f.sum_comp (fun j => (X.weights j).classes)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← X.good, ← Y.good, hf]
  change parityCharacter (overlapParity R.dual (fun j => (X.weights j).classes) (e s)) =
    parityCharacter (overlapParity R.dual (fun j => (Y.weights j).classes) (e t))
  rw [overlapParity_e, overlapParity_e, hs, ← X.good, ← Y.good, hst]

theorem goodPartAubert : GoodPartAubertStatement.{u,v,w,i,g,r,o,l} := by
  intro W _ _ K B R J x X hx
  refine ⟨assigned_bijection hx,?_⟩
  intro y Y hy h htemp q I hq hbr hn
  obtain ⟨f,hf,pf⟩ := hx
  obtain ⟨g,hg,pg⟩ := hy
  refine ⟨f,g,hf,hg,?_⟩
  intro j
  obtain ⟨hu,he⟩ := branching_source hbr (old_free X htemp) hn j
  refine ⟨hu,?_⟩
  intro k hk
  obtain ⟨hm,hres⟩ := he k hk
  refine ⟨hm,?_⟩
  intro s t hst
  have ht := hres ((B.P y).family.gen t)
  rw [hq s t hst] at ht
  refine (pf j ((B.P x).family.gen s)).trans (Eq.trans ?_ (pg k ((B.P y).family.gen t)).symm)
  exact congrArg₂ (· * ·) (correction X Y h s t hst) ht

end Langlands.Endoscopy.CoTempered
