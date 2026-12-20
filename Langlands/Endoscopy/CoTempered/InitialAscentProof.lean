import Langlands.Endoscopy.CoTempered.InitialAscent

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u v a
namespace Ascent
variable {W : Type u} {U : Type a} {S : DerivativeSystem.{u,v} W}
  {j : S.Rep ↪ U} {D : W → ℕ → Module.End ℕ (U →₀ ℕ)}
  {b : W} {σ τ : S.Rep} {k d : ℕ}

private def Reduced (S : DerivativeSystem.{u,v} W) (σ : S.Rep) : Prop :=
  ∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
    (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none

private def Removed (S : DerivativeSystem.{u,v} W) (σ τ : S.Rep) (b : W) (k d : ℕ) : Prop :=
  S.param τ + Multiset.replicate (2*k-1) (b,1) + {(b,d)} = S.param σ

private theorem original (hp : Removed S σ τ b k d) {x : W × ℕ} (hx : x ∈ S.param τ) :
    x ∈ S.param σ := by
  rw [← hp]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hx)))

private theorem missing (hr : Reduced S σ) (hk : (S.param σ).count (b,1) = 2*k)
    (hp : Removed S σ τ b k d) (hd : 1 ≤ d) : (b,d) ∉ S.param τ := by
  intro hm
  have hc := congrArg (Multiset.count (b,d)) hp
  simp only [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_replicate] at hc
  have ht := Multiset.count_pos.mpr hm
  by_cases h : d = 1
  · subst d
    rw [ite_eq_left rfl] at hc
    omega
  have := (hr _ _ (by omega : 2 ≤ d) (original hp hm)).1
  omega

private theorem retained (hp : Removed S σ τ b k d) {c : W} {e : ℕ}
    (he : (c,e) ≠ (b,1)) (hd : (c,e) ≠ (b,d)) :
    (S.param τ).count (c,e) = (S.param σ).count (c,e) := by
  rw [← hp, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_singleton, ite_eq_right (Ne.symm he), ite_eq_right hd, add_zero, add_zero]

private theorem move (hS : S.Criterion) (hp : Removed S σ τ b k d)
    (hm : (S.param τ).count (b,d+2) = 1)
    {τ' : S.Rep} (h : S.deriv b (d+2) τ = some τ') (hd : 1 ≤ d) :
    Removed S σ τ' b k (d+2) := by
  have hn := Multiset.count_pos.mp (hm ▸ (by decide : 0 < 1) :
    0 < (S.param τ).count (b,d+2))
  have hf := Multiset.filter_add_not (· = (b,d+2)) (S.param τ)
  rw [Multiset.filter_eq', hm, Multiset.replicate_one] at hf
  unfold Removed
  rw [hS.param_deriv τ τ' b _ (by omega) hn h, lowerBlocks, ite_eq_left (by omega : 2 < d+2),
    hm, Multiset.replicate_one, Nat.add_sub_cancel]
  conv => rhs; rw [← hp, ← hf]
  ac_rfl

private theorem inherit_reduced (hS : S.Criterion) (hr : Reduced S σ)
    (hk : (S.param σ).count (b,1) = 2*k)
    (hp : Removed S σ τ b k d)
    (ht : ∀ e, (b,e) ∈ S.param σ → Odd e ∧ e ≤ d)
    (hg : ∀ c e, (c,e) ∈ S.param τ → S.gen τ c e =
      if c = b then -S.gen σ c e else S.gen σ c e) : Reduced S τ := by
  intro c e he hm
  have ho := original hp hm
  have hne : (c,e) ≠ (b,d) := by
    rintro heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact missing hr hk hp (by omega) hm
  have hc := retained hp (show (c,e) ≠ (b,1) from fun h => by
    have := snd_eq_of_pair_eq h
    omega) hne
  obtain ⟨hle,hz⟩ := hr c e he ho
  refine ⟨hc.trans_le hle, (hS.deriv_eq_none_iff τ c e he hm).mpr ?_⟩
  rcases (hS.deriv_eq_none_iff σ c e he ho).mp hz with ⟨he',hl,hn⟩ | ⟨rfl,hn⟩
  · have hl' : (c,e-2) ∈ S.param τ := by
      by_cases heq : c = b
      · subst c
        have hd := (ht _ ho).2
        have h1 : 1 < d := by omega
        by_cases h : e - 2 = 1
        · rw [h]
          have hcount := congrArg (Multiset.count (b,1)) hp
          simp only [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_singleton,
            ite_eq_right (pair_ne (ne_of_lt h1))] at hcount
          apply Multiset.count_pos.mp
          have := Multiset.count_pos.mpr (show (b,1) ∈ S.param σ by rwa [← h])
          omega
        apply Multiset.count_pos.mp
        rw [retained hp (pair_ne h) (pair_ne (by omega : e-2 ≠ d))]
        exact Multiset.count_pos.mpr hl
      apply Multiset.count_pos.mp
      rw [retained hp (fun h => heq (congrArg Prod.fst h)) (fun h => heq (congrArg Prod.fst h))]
      exact Multiset.count_pos.mpr hl
    refine Or.inl ⟨he',hl',?_⟩
    rw [hg _ _ hm, hg _ _ hl']
    split <;> simp [hn]
  · have hb : c ≠ b := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr (ht _ ho).1) (by decide)
    exact Or.inr ⟨rfl, by rw [hg _ _ hm, ite_eq_right hb, hn]⟩

private theorem ascend (hS : S.Criterion)
    (hD : ∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 1 → S.deriv b d σ = some σ' →
      D b d (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 1)
    {σ₀ : S.Rep} {m : ℕ} (hk : 0 < k) (hc : (S.param σ).count (b,1) = 2*k)
    (hodd : ∀ e, (b,e) ∈ S.param σ → Odd e) (hr : Reduced S σ)
    (hz : (D b 1 ^ k) (Finsupp.single (j σ) 1) = Finsupp.single (j σ₀) m)
    (hp : S.param σ₀ + Multiset.replicate (2*k) (b,1) = S.param σ)
    (hg : ∀ c e, (c,e) ∈ S.param σ₀ → S.gen σ₀ c e = S.gen σ c e)
    (i : ℕ) (ht : (b,2*i+1) ∈ S.param σ) :
    ∃ τ, ascentJacquet D b k i (Finsupp.single (j σ) 1) = Finsupp.single (j τ) m ∧
      Removed S σ τ b k (2*i+1) ∧
      ∀ c e, (c,e) ∈ S.param τ → S.gen τ c e =
        if c = b ∧ e < 2*i+1 then -S.gen σ c e else S.gen σ c e := by
  induction i with
  | zero =>
    refine ⟨σ₀,hz,?_,?_⟩
    · unfold Removed
      conv => rhs; rw [← hp, show 2*k = 2*k-1+1 by omega, Multiset.replicate_succ]
      rw [add_assoc, add_comm (Multiset.replicate _ _), Multiset.singleton_add]
    · intro c e he
      rw [hg _ _ he, ite_eq_right]
      rintro ⟨rfl,hl⟩
      obtain ⟨n,hn⟩ := hodd e (by rw [← hp]; exact Multiset.mem_add.mpr (.inl he))
      omega
  | succ i ih =>
    change (b,2*i+3) ∈ S.param σ at ht
    obtain ⟨hle,hnone⟩ := hr b _ (by omega) ht
    have hprior := (hS.deriv_eq_none_iff σ b _ (by omega) ht).mp hnone
    obtain ⟨hl,hne⟩ := (hprior.resolve_right (by omega)).2
    change (b,2*i+1) ∈ S.param σ at hl
    change S.gen σ b (2*i+3) ≠ S.gen σ b (2*i+1) at hne
    have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp
      ((hS.gen_sq _ _ _ ht).trans (hS.gen_sq _ _ _ hl).symm)).resolve_left hne
    obtain ⟨τ,hJ,hp',hg'⟩ := ih hl
    have hn := missing hr hc hp' (by omega)
    have hmul : (S.param τ).count (b,2*i+3) = 1 := by
      rw [retained hp' (pair_ne (by omega)) (pair_ne (by omega))]
      have := Multiset.count_pos.mpr ht
      omega
    have hmem := Multiset.count_pos.mp (hmul.trans_gt (by decide))
    obtain ⟨τ',h⟩ := Option.ne_none_iff_exists'.mp (show S.deriv b (2*i+3) τ ≠ none by
      rw [Ne, hS.deriv_eq_none_iff _ _ _ (by omega) hmem]
      rintro (⟨_,hm,_⟩ | ⟨he,_⟩)
      · exact hn hm
      · omega)
    refine ⟨τ',?_,move hS hp' hmul h (by omega),?_⟩
    · rw [ascentJacquet, Module.End.mul_apply, hJ,
        show Finsupp.single (j τ) m = m • Finsupp.single (j τ) (1 : ℕ) by
          simp [Finsupp.smul_single], map_smul, hD _ _ _ _ (by omega) hmul h,
          Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro c e he
      rw [hS.param_deriv _ _ _ _ (by omega) hmem h, mem_lowerBlocks] at he
      rcases he with ⟨he,hneq⟩ | ⟨_,_,heq⟩
      · rw [hS.gen_deriv_other _ _ _ _ (by omega) hmem h _ _ he hneq, hg' _ _ he]
        by_cases hb : c = b
        · subst c
          obtain ⟨n,hodd'⟩ := hodd e (original hp' he)
          have hne' : e ≠ 2*i+1 := fun h' => hn (h' ▸ he)
          simp only [show e < 2*(i+1)+1 ↔ e < 2*i+1 by omega]
        simp [hb]
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        rw [hS.gen_deriv_lowered _ _ _ _ (by omega) hmem h, hg' _ _ hmem,
          ite_eq_right (by omega), ite_eq_left ⟨rfl,by omega⟩]
        exact hneg

end Ascent

open Ascent in
theorem initialAscent : InitialAscentStatement.{u,v,a} := by
  intro W U S j D hS hD σ σ₀ b k y m hk _ hc ht ho hr hz hp hg
  obtain ⟨τ,hJ,hp',hg'⟩ := ascend hS hD hk hc (fun e he => (ho e he).1) hr hz hp hg y ht
  have hgen : ∀ c d, (c,d) ∈ S.param τ → S.gen τ c d =
      if c = b then -S.gen σ c d else S.gen σ c d := by
    intro c d hd
    rw [hg' _ _ hd]
    by_cases h : c = b
    · subst c
      have hlt := (ho _ (original hp' hd)).2
      have hne : d ≠ 2*y+1 := fun he => missing hr hc hp' (by omega) (he ▸ hd)
      simp [lt_of_le_of_ne hlt hne]
    simp [h]
  exact ⟨τ,hJ,hp',hgen,inherit_reduced hS hr hc hp' ho hgen⟩

end Langlands.Endoscopy.CoTempered
