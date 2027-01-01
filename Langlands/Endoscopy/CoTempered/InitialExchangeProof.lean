import Langlands.Endoscopy.CoTempered.InitialUnitaryOnSupport

/-! # The sign exchange for an isolated class of even multiplicity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe u v a
namespace Exchange
variable {W : Type u} {U : Type a} {S : DerivativeSystem.{u,v} W} {j : S.Rep ↪ U}
  {a : Equiv.Perm U} {b : W} {F I : Module.End ℕ (U →₀ ℕ)} {t σ : S.Rep}

private theorem other {p q r : U} {v : U →₀ ℕ}
    (hi : I v = single p 1 + single q 1)
    (hf : v ≤ F (single p 1)) (he : single p 1 + single r 1 = I (F (single p 1))) :
    q = r := by
  obtain ⟨w,hw⟩ := exists_add_of_le hf
  rw [hw,map_add,hi,add_assoc] at he
  have h := DFunLike.congr_fun (add_left_cancel he) q
  by_contra hn
  rw [single_eq_of_ne hn, Finsupp.add_apply, single_eq_same] at h
  omega

private theorem base (R : InitialRankOneOnSupport S j a b F I) (ht : InitialDiscrete S t)
    (hb : ∀ d, (b,d) ∉ S.param t) (hi : single (j σ) 1 ≤ I (single (j t) 1)) :
    ∃ τ, j τ = a (j σ) ∧ S.gen τ b 1 = -S.gen σ b 1 ∧
      I (single (j t) 1) (j τ) ≠ 0 := by
  obtain ⟨⟨x,y,hs,hg,hx,hy⟩,he⟩ := R.atMember ht hb hi
  have hm : σ = x ∨ σ = y := by
    by_contra! hn
    have hc := single_le_iff.mp hi
    rw [hs, Finsupp.add_apply, single_eq_of_ne (show j σ ≠ j x from fun h => hn.1 (j.injective h)),
      single_eq_of_ne (show j σ ≠ j y from fun h => hn.2 (j.injective h))] at hc
    omega
  rcases hm with rfl | rfl
  · exact ⟨y, other hs hx he, by rw [hg,neg_neg], by simp [hs]⟩
  · exact ⟨x, other (hs.trans (add_comm _ _)) hy he, hg, by simp [hs]⟩

private theorem descend (hS : S.Criterion) (hb : ∀ d, (b,d) ∈ S.param σ → d = 1)
    (hr : ∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none)
    (hp : S.param σ = S.param t + Multiset.replicate 2 (b,1))
    (hg : ∀ c d, (c,d) ∈ S.param t → S.gen t c d = S.gen σ c d) :
    ∀ c d, 2 ≤ d → (c,d) ∈ S.param t →
      (S.param t).count (c,d) ≤ 1 ∧ S.deriv c d t = none := by
  intro c d hd hm
  have hm' : (c,d) ∈ S.param σ := hp.symm ▸ Multiset.mem_add.mpr (Or.inl hm)
  have hn : c ≠ b := by rintro rfl; have := hb d hm'; omega
  obtain ⟨hc,hz⟩ := hr c d hd hm'
  refine ⟨?_,(hS.deriv_eq_none_iff _ _ _ hd hm).mpr ?_⟩
  · rw [hp,Multiset.count_add] at hc
    omega
  rcases (hS.deriv_eq_none_iff _ _ _ hd hm').mp hz with ⟨hd',hl,he⟩ | ⟨rfl,he⟩
  · have hl' : (c,d-2) ∈ S.param t := by simpa [hp, Multiset.mem_replicate, hn] using hl
    exact .inl ⟨hd',hl',by rw [hg _ _ hm, hg _ _ hl']; exact he⟩
  exact .inr ⟨rfl,by rw [hg _ _ hm,he]⟩

end Exchange

open Exchange in
/-- An isolated class of positive even multiplicity at length one keeps its
parameter and has its generator value negated under Aubert duality. -/
theorem initialExchangeOnSupport : InitialExchangeOnSupportStatement.{u,v,a} := by
  intro W U S j a b F I hS P ha R σ hb hpos he ho hr
  obtain ⟨k,hk⟩ := he
  induction k generalizing σ with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,hi⟩ := R.remove σ hb hpos ⟨_,hk⟩ ho hr
    obtain ⟨s,hs,hφ,hg'⟩ := P t (j σ) (Nat.ne_of_gt (single_le_iff.mp hi))
    have hse := j.injective hs
    subst s
    have hg (c d) (h : (c,d) ∈ S.param t) := (hg' c d h).symm
    have hb' (d) (hd : (b,d) ∈ S.param t) : d = 1 :=
      hb d (hφ.symm ▸ Multiset.mem_add.mpr (Or.inl hd))
    have hc : (S.param t).count (b,1) = k+k := by
      rw [hφ,Multiset.count_add,Multiset.count_replicate_self] at hk
      omega
    have ho' (c) (hn : c ≠ b) : (S.param t).count (c,1) ≤ 1 := by
      have h := ho c hn
      rw [hφ,Multiset.count_add] at h
      omega
    have hr' := descend hS hb hr hφ hg
    by_cases hz : k = 0
    · have h0 : (S.param t).count (b,1) = 0 := by omega
      have hdis : InitialDiscrete S t := by
        refine ⟨fun c => ?_, hr'⟩
        by_cases h : c = b
        · rw [h,h0]; decide
        exact ho' c h
      have hnone : ∀ d, (b,d) ∉ S.param t := by
        intro d hd
        rw [hb' d hd] at hd
        exact Multiset.count_eq_zero.mp h0 hd
      obtain ⟨τ,hτ,he,hi'⟩ := base R hdis hnone hi
      obtain ⟨s,hs,hs',_⟩ := P t (j τ) hi'
      obtain rfl := j.injective hs
      exact ⟨s,hτ,hs'.trans hφ.symm,he⟩
    · obtain ⟨s,hs,hp,he⟩ := ih t hb' (by omega) ho' hr' hc
      have hi' : I (single (j s) 1) (a (j σ)) ≠ 0 := by
        rw [hs,← aubertAction_single,← ha, aubertAction_apply]
        exact Nat.ne_of_gt (single_le_iff.mp hi)
      obtain ⟨τ,hτ,hp',hg'⟩ := P s (a (j σ)) hi'
      have hm := Multiset.count_pos.mp (show 0 < (S.param t).count (b,1) by omega)
      exact ⟨τ,hτ,by rw [hp',hp,hφ],by rw [hg' _ _ (hp.symm ▸ hm),he,hg _ _ hm]⟩

/-- An unconditional split in particular gives the split at an occurring member. -/
theorem InitialRankOne.onSupport {W U : Type*} {S : DerivativeSystem W}
    {j : S.Rep ↪ U} {a : Equiv.Perm U} {b : W} {F I : Module.End ℕ (U →₀ ℕ)}
    (R : InitialRankOne S j a b F I) : InitialRankOneOnSupport S j a b F I :=
  ⟨R.remove,fun t ht hb _ _ => R.split t ht hb,R.alternating⟩

/-- The exchange with the stronger hypothesis of unconditional splitting. -/
theorem initialExchange : InitialExchangeStatement.{u,v,a} := by
  intro W U S j a b F I hS P ha R
  exact initialExchangeOnSupport S j a b F I hS P ha R.onSupport

end Langlands.Endoscopy.CoTempered
