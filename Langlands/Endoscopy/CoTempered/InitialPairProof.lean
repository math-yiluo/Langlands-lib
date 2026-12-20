import Langlands.Endoscopy.CoTempered.InitialPair

/-! # The derivative iteration for the odd initial case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u v w a
namespace PairCalculation

variable {W : Type u} {U : Type a} {S : DerivativeSystem.{u,v} W}
  {j : S.Rep ↪ U} {D : W → ℕ → Module.End ℕ (U →₀ ℕ)}
  {T : Setting.{u,v,w} S}

private def Reduced (T : Setting S) : Prop :=
  ∀ c d, 2 ≤ d → (c,d) ∈ T.φ₀ → T.φ₀.count (c,d) ≤ 1 ∧ S.deriv c d T.σ₀ = none

private def Old (T : Setting S) (σ : S.Rep) : Prop :=
  ∀ c e, (c,e) ∈ T.φ₀ → S.gen σ c e = S.gen T.σ₀ c e

/-- When the moving pair lies above the old blocks, its character agrees
with that of the highest old block if one exists. -/
private def Aligned (T : Setting S) (d : ℕ) (σ : S.Rep) : Prop :=
  ∀ e, (T.b,e) ∈ T.φ₀ → e < d → (∀ t, (T.b,t) ∈ T.φ₀ → t ≤ e) →
    S.gen σ T.b d = S.gen T.σ₀ T.b e

private theorem aligned_start (hS : S.Criterion) (hI : T.Inputs)
    {π : T.Summand} (hπ : T.IsHNT π) : Aligned T T.n (T.dual π) := by
  intro e he hen hmax
  have hU : ¬ ∃ t, (T.b,t) ∈ T.φ₀ ∧ T.n ≤ t := by
    rintro ⟨t, ht, hnt⟩
    exact hen.not_ge (hnt.trans (hmax t ht))
  have hL : ∃ t, (T.b,t) ∈ T.φ₀ ∧ t < T.n := ⟨e,he,hen⟩
  obtain ⟨hm, _, hl⟩ := lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr hL)
  have heq : T.dLow = e := le_antisymm (hmax _ hm) (hl _ he hen)
  have hp := T.lower_sign hS hI π hπ hU (Or.inl hL)
  have hpos : 0 < e := T.len_pos _ he
  rw [heq, formalValue, ite_eq_right hpos.ne', T.pairing π T.b T.n T.gl_mem, T.pairing₀ _ _ he,
    correction_add_pair _ _ (T.parity e he)] at hp
  exact mul_left_cancel₀ (show correction T.φ₀ T.b e ≠ 0 by unfold correction; split <;> simp) hp

private theorem prior (hS : S.Criterion) (hr : Reduced T)
    {c : W} {d : ℕ} (hd : 3 ≤ d) (hm : (c,d) ∈ T.φ₀) :
    (c,d-2) ∈ T.φ₀ ∧ S.gen T.σ₀ c d ≠ S.gen T.σ₀ c (d-2) := by
  have h := (hS.deriv_eq_none_iff T.σ₀ c d (by omega) (T.param₀.symm ▸ hm)).mp
    (hr c d (by omega) hm).2
  rw [T.param₀] at h
  exact (h.resolve_right (fun h => by omega)).2

private theorem below (hS : S.Criterion) (hr : Reduced T) (hn : Odd T.n)
    {d : ℕ} (hd : Odd d) (ha : (T.b,d) ∉ T.φ₀) :
    ∀ t, (T.b,t) ∈ T.φ₀ → t ≤ d-2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hot := Nat.not_even_iff_odd.mp (fun he => (Nat.not_even_iff_odd.mpr hn)
      ((T.parity t ht).mp he))
    obtain ⟨i, hi⟩ := hd
    obtain ⟨k, hk⟩ := hot
    by_cases he : t = d
    · exact (ha (he ▸ ht)).elim
    by_cases h : t < d
    · omega
    have := ih (t-2) (by omega) (prior hS hr (by omega) ht).1
    omega

private theorem still_none (hS : S.Criterion) (hr : Reduced T)
    {σ : S.Rep} (ho : Old T σ) (hm : T.φ₀ ≤ S.param σ)
    {c : W} {d : ℕ} (hd : 2 ≤ d) (he : (c,d) ∈ T.φ₀) : S.deriv c d σ = none := by
  apply (hS.deriv_eq_none_iff σ c d hd (Multiset.mem_of_le hm he)).mpr
  have h := (hS.deriv_eq_none_iff T.σ₀ c d hd (T.param₀.symm ▸ he)).mp (hr c d hd he).2
  rw [T.param₀] at h
  rw [ho c d he]
  rcases h with ⟨h,he',h'⟩ | h
  · exact Or.inl ⟨h, Multiset.mem_of_le hm he', by rw [ho c _ he']; exact h'⟩
  · obtain ⟨rfl,h⟩ := h
    exact Or.inr ⟨rfl, (ho c 2 he).trans h⟩

private theorem lower_pair {b : W} {d : ℕ} {φ : Multiset (W × ℕ)} (hd : 3 ≤ d)
    (ha : (b,d) ∉ φ) :
    lowerBlocks b d (φ + Multiset.replicate 2 (b,d)) =
      φ + Multiset.replicate 2 (b,d-2) := by
  have hf : φ.filter (· ≠ (b,d)) = φ := Multiset.filter_eq_self.mpr fun _ hm eq => ha (eq ▸ hm)
  simp [lowerBlocks, show 2 < d by omega, Multiset.filter_add, hf, Multiset.replicate_succ,
    Multiset.count_eq_zero.mpr ha]

private theorem step (hS : S.Criterion) (hD : InitialPairRules S j D)
    (hr : Reduced T) (hn : Odd T.n) {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {σ : S.Rep} (hp : S.param σ = T.φ₀ + Multiset.replicate 2 (T.b,d))
    (ho : Old T σ) (hal : Aligned T d σ) :
    ∃ σ', (D T.b d ^ 2) (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 2 ∧
      S.param σ' = T.φ₀ + Multiset.replicate 2 (T.b,d-2) ∧ Old T σ' ∧ Aligned T (d-2) σ' ∧
      ((T.b,1) ∉ T.φ₀ → S.gen σ' T.b (d-2) = S.gen σ T.b d) := by
  have hle : T.φ₀ ≤ S.param σ := hp.symm ▸ Multiset.le_add_right _ _
  by_cases hm : (T.b,d) ∈ T.φ₀
  · have hd' := (prior hS hr hd hm).1
    have hcnt := (hr T.b d (by omega) hm).1
    have hpos := Multiset.count_pos.mpr hm
    obtain ⟨σ', h, hp', hv⟩ := hD.previous σ T.φ₀ T.b d hd hp (by omega)
      (still_none hS hr ho hle (by omega) hm)
    refine ⟨σ', h, hp', fun c e he => (hv c e he).trans (ho c e he), ?_, ?_⟩
    · intro e _ he hmax
      exact (he.not_ge (hmax _ hd')).elim
    · intro h
      have := below hS hr hn (show Odd 1 by decide) h d hm
      omega
  · have he : (T.b,d) ∈ S.param σ := by rw [hp]; simp
    have hs : S.deriv T.b d σ ≠ none := by
      intro hh
      have h := (hS.deriv_eq_none_iff σ T.b d (by omega) he).mp hh
      obtain ⟨_,hm',hne⟩ := h.resolve_right (fun h => by omega)
      have hf : (T.b,d-2) ∈ T.φ₀ := by
        rw [hp, Multiset.mem_add] at hm'
        exact hm'.resolve_right (by simp [show d-2 ≠ d by omega])
      exact hne ((hal _ hf (by omega) (below hS hr hn hodd hm)).trans (ho _ _ hf).symm)
    obtain ⟨σ',hv⟩ := Option.ne_none_iff_exists'.mp hs
    have hcnt : (S.param σ).count (T.b,d) = 2 := by
      rw [hp, Multiset.count_add, Multiset.count_eq_zero.mpr hm, Multiset.count_replicate_self]
    have hg := hS.gen_deriv_lowered σ σ' T.b d hd he hv
    refine ⟨σ', hD.full σ σ' T.b d hd hcnt hv, ?_, ?_, ?_, fun _ => hg⟩
    · rw [hS.param_deriv σ σ' T.b d (by omega) he hv, hp, lower_pair hd hm]
    · intro c e hc
      exact (hS.gen_deriv_other σ σ' T.b d (by omega) he hv c e (Multiset.mem_of_le hle hc)
        (fun eq => hm (eq ▸ hc))).trans (ho c e hc)
    · intro e he' hlt hmax
      exact hg.trans (hal _ he' (by omega) hmax)

private theorem descend (hS : S.Criterion) (hD : InitialPairRules S j D)
    (hr : Reduced T) (hn : Odd T.n) (l : ℕ) {σ : S.Rep}
    (hp : S.param σ = T.φ₀ + Multiset.replicate 2 (T.b,2*l+1))
    (ho : Old T σ) (hal : Aligned T (2*l+1) σ) :
    ∃ σ', pairJacquet D T.b l (Finsupp.single (j σ) 1) = Finsupp.single (j σ') (2 ^ l) ∧
      S.param σ' = T.φ₀ + Multiset.replicate 2 (T.b,1) ∧ Old T σ' ∧
      ((T.b,1) ∉ T.φ₀ → S.gen σ' T.b 1 = S.gen σ T.b (2*l+1)) := by
  induction l generalizing σ with
  | zero => exact ⟨σ, by simp [pairJacquet], hp, ho, fun _ => rfl⟩
  | succ l ih =>
    rw [show 2*(l+1)+1 = 2*l+3 by omega] at hp hal ⊢
    obtain ⟨σ₁,hD₁,hp₁,ho₁,ha₁,hg⟩ := step hS hD hr hn (by omega) ⟨l+1, by omega⟩ hp ho hal
    rw [show 2*l+3-2 = 2*l+1 by omega] at hp₁ ha₁ hg
    obtain ⟨σ',hD',hp',ho',hg'⟩ := ih hp₁ ho₁ ha₁
    refine ⟨σ', ?_, hp', ho', fun h => (hg' h).trans (hg h)⟩
    rw [pairJacquet, Module.End.mul_apply, hD₁,
      show (Finsupp.single (j σ₁) (2 : ℕ)) = (2 : ℕ) • Finsupp.single (j σ₁) 1 by
        simp [Finsupp.smul_single], map_smul, hD', Finsupp.smul_single, smul_eq_mul, pow_succ']

end PairCalculation

open PairCalculation

theorem initialPair : InitialPairStatement.{u,v,w,a} := by
  intro W U S j D hS hD T hI hr π hπ hn
  have he : 2*(T.n/2)+1 = T.n := by obtain ⟨k,hk⟩ := hn; omega
  obtain ⟨σ',h,hp,ho,hg⟩ := descend hS hD (T := T) hr hn (T.n/2) (σ := T.dual π)
    (by rw [he]; exact T.param π) (T.restrict π) (by rw [he]; exact aligned_start hS hI hπ)
  rw [he] at hg
  refine ⟨σ', h, hp, fun c e he => (ho c e he).trans (T.restrict π c e he).symm, hg, ?_⟩
  intro c d hd hm
  have hm' : (c,d) ∈ T.φ₀ := by
    rw [hp, Multiset.mem_add] at hm
    exact hm.resolve_right (by simp [show d ≠ 1 by omega])
  refine ⟨?_, still_none hS hr ho (by rw [hp]; exact Multiset.le_add_right _ _) hd hm'⟩
  rw [hp, Multiset.count_add, Multiset.count_replicate, ite_eq_right
    (fun he => show False by have := snd_eq_of_pair_eq he; omega), add_zero]
  exact (hr c d hd hm').1

end Langlands.Endoscopy.CoTempered
