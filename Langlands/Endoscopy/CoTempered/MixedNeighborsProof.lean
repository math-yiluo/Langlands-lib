import Langlands.Endoscopy.CoTempered.MixedNeighbors

/-! # Transport of the neighbor tests through the mixed replacement -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedReplacement
universe w v j
namespace MixedNeighbors
variable {W : Type w} [DecidableEq W] {S : DerivativeSystem.{w,v} W}

omit [DecidableEq W] in
private theorem transfer (hS : S.Criterion) {b : W} {k l : ℕ} {σ τ : S.Rep}
    (hk : (b,k) ∈ S.param σ) (hl : 2*l ≤ k)
    (gap : ∀ i, 0 < i → i < l → (b,k-2*i) ∉ S.param σ)
    (mem : ∀ e, e ≤ k → ((b,e) ∈ S.param σ ↔ (b,e) ∈ S.param τ))
    (gen : ∀ e, e ≤ k → (b,e) ∈ S.param σ → S.gen σ b e = S.gen τ b e)
    (h : S.chain b k l σ ≠ none) : S.chain b k l τ ≠ none := by
  by_cases hz : l = 0
  · simp [hz, DerivativeSystem.chain_zero]
  have ht := (DerivativeSystem.chain_ne_none_iff hS b l k σ (by omega) hl hk gap).mp h
  apply (DerivativeSystem.chain_ne_none_iff hS b l k τ (by omega) hl ((mem k le_rfl).mp hk)
    (fun i hi hi' hm => gap i hi hi' ((mem _ (Nat.sub_le ..)).mpr hm))).mpr
  unfold ChainTest at ht ⊢
  rw [← gen k le_rfl hk]
  refine ⟨ht.1, fun hlt he => ?_⟩
  have hm := (mem _ (Nat.sub_le ..)).mpr he
  rw [← gen _ (Nat.sub_le ..) hm]
  exact ht.2 hlt hm

private theorem support {φ ψ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (C : StarChain φ p) (hc : C.CaseC)
    (hbal : ψ + (Multiset.replicate (C.m - 2 + 1) (C.ρ,C.d) + {(C.ρ,C.t)}) =
      φ + (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ,C.d - 2) else 0)) :
    (∀ b e, (b,e) ∈ ψ → (b,e) ∈ φ) ∧
    (∀ b e, b ≠ C.ρ ∨ e < C.d → (b,e) ∈ φ → (b,e) ∈ ψ) ∧ (C.ρ,C.t) ∉ ψ := by
  have hd := C.hd
  have dt := C.dt
  refine ⟨?_,?_,?_⟩
  · intro b e he
    have h : (b,e) ∈ ψ + (Multiset.replicate (C.m - 2 + 1) (C.ρ,C.d) + {(C.ρ,C.t)}) :=
      Multiset.mem_add.mpr (Or.inl he)
    rw [hbal, Multiset.mem_add] at h
    rcases h with h | h
    · exact h
    split at h
    · rw [(Multiset.mem_replicate.mp h).2]
      exact hc.1.resolve_left (by omega)
    · simp at h
  · intro b e h he
    have hm : (b,e) ∈ φ + (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ,C.d - 2)
        else 0) := Multiset.mem_add.mpr (Or.inl he)
    rw [← hbal, Multiset.mem_add, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_singleton] at hm
    rcases hm with hm | ⟨_,hm⟩ | hm
    · exact hm
    · obtain ⟨hb,he'⟩ := Prod.mk.inj hm
      exact absurd (h.resolve_left (not_not.mpr hb)) (by omega)
    · obtain ⟨hb,he'⟩ := Prod.mk.inj hm
      exact absurd (h.resolve_left (not_not.mpr hb)) (by omega)
  · intro ht
    have hpos := Multiset.count_pos.mpr ht
    have h := congrArg (Multiset.count (C.ρ,C.t)) hbal
    have hne : (C.ρ,C.d-2) ≠ (C.ρ,C.t) := fun eq => by
      have := (Prod.mk.inj eq).2; omega
    have hz : (if 2 < C.d then Multiset.replicate (C.m - 2) (C.ρ,C.d - 2) else
        (0 : Multiset (W × ℕ))).count (C.ρ,C.t) = 0 := by
      split
      · rw [Multiset.count_replicate, ite_eq_right hne]
      · simp
    simp only [Multiset.count_add, hz, Multiset.count_replicate, Multiset.count_singleton,
      ite_true] at h
    by_cases he : C.d = C.t
    · rw [← he] at h hpos
      rw [ite_eq_left rfl] at h
      unfold StarChain.m at h
      omega
    · have := C.single _ (by omega : C.d < C.t) le_rfl C.parity
      omega

omit [DecidableEq W] in
private theorem lower {σ τ : S.Rep} (hS : S.Criterion) (T : Setting.{w,v,j} S)
    (π : T.Summand) (hI : T.Inputs) (hπ : T.IsHNT π)
    (same : ∀ e, (T.b,e) ∈ S.param σ ↔ (T.b,e) ∈ T.φ₀)
    (mem : ∀ e, (T.b,e) ∈ S.param (T.dual π) ↔ (T.b,e) ∈ S.param τ)
    (gen : ∀ e, (T.b,e) ∈ S.param (T.dual π) → S.gen (T.dual π) T.b e = S.gen τ T.b e)
    (hlt : ∀ e, (T.b,e) ∈ S.param σ → e < T.n) :
    S.chain T.b T.n ((T.n - lowerNeighbor (S.param σ) T.b T.n)/2) τ ≠ none := by
  have he : lowerLengths (S.param σ) T.b T.n = lowerLengths T.φ₀ T.b T.n := by
    ext e
    simp only [lowerLengths, Finset.mem_filter, mem_lengths, same]
  have hl : lowerNeighbor (S.param σ) T.b T.n = T.dLow := by
    simp [lowerNeighbor, Setting.dLow, he]
  have hu : ¬∃ e, (T.b,e) ∈ T.φ₀ ∧ T.n ≤ e := by
    rintro ⟨e,hm,hn⟩
    exact (hlt e ((same e).mpr hm)).not_ge hn
  rw [hl]
  refine transfer hS ((T.mem_param π).mpr (Or.inr rfl)) (by omega) ?_
    (fun e _ => mem e) (fun e _ => gen e) (hI.lower π hπ hu)
  intro i hi hi' hm
  rcases (T.mem_param π).mp hm with hm | hm
  · have hlt' : T.n-2*i < T.n := by omega
    have h := (lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr ⟨_,hm,hlt'⟩)).2.2 _ hm hlt'
    change T.n - 2*i ≤ T.dLow at h
    omega
  · have := (Prod.mk.inj hm).2
    omega
end MixedNeighbors
open MixedNeighbors

/-- The two tests for the mixed base, and the character value on an empty odd line. -/
theorem mixedNeighbors : MixedNeighborsStatement.{w,v,j} := by
  intro replace W inst φ p S T π C dual hρ hg σ τ hS hI hπ hφ hc hself hσ hsh hτ hr hv hdesc
  subst φ
  have hd := C.hd
  have dt := C.dt
  have hp := C.parity
  have hm := hc.2.2.1
  have hn := T.n_pos
  have hR := replace (C.mixed dual (T.b,⟨T.n,T.n_pos⟩) hρ hg) (fun _ => 1) (fun _ _ => True)
    (fun z hz => ⟨T.len_pos z hz,hself z hz,trivial⟩) hd dt hp.symm
    (show C.m = C.m - 2 + 2 by omega) (C.mem _ dt le_rfl hp) Nat.one_pos
  obtain ⟨sub,back,top⟩ := support (ψ := S.param σ) C hc (by rw [hσ]; exact hR.2.1)
  have survive (e : ℕ) (hl : C.d ≤ e) (hu : e < C.t) (he : e%2 = C.d%2) :
      (C.ρ,e) ∈ S.param σ := by
    rw [hσ]
    exact hR.2.2.1 e hl hu (C.mem e hl hu.le he)
  have same (e : ℕ) (ha : T.b ≠ C.ρ ∨ e < C.d) :
      (T.b,e) ∈ S.param σ ↔ (T.b,e) ∈ T.φ₀ := ⟨sub _ _, back _ _ ha⟩
  have gen (e : ℕ) (ha : T.b ≠ C.ρ ∨ e < C.d) (he : (T.b,e) ∈ S.param σ) :
      S.gen σ T.b e = S.gen T.σ₀ T.b e := by
    rw [hsh _ _ he, JacquetBlocks.shifted, ite_eq_right]
    exact fun h => (ha.resolve_left (not_not.mpr h.1)).not_ge (by have := h.2.1; omega)
  have mem' (e : ℕ) (ha : T.b ≠ C.ρ ∨ e < C.d) :
      (T.b,e) ∈ S.param (T.dual π) ↔ (T.b,e) ∈ S.param τ := by
    rw [T.mem_param, hτ, Multiset.mem_add, same e ha, Multiset.mem_replicate]
    simp
  have gen' (e : ℕ) (ha : T.b ≠ C.ρ ∨ e < C.d) (he : (T.b,e) ∈ S.param (T.dual π)) :
      S.gen (T.dual π) T.b e = S.gen τ T.b e := by
    rcases (T.mem_param π).mp he with he | he
    · have hs := (same _ ha).mpr he
      rw [T.restrict π _ _ he,hr _ _ hs,gen _ ha hs]
    · have := (Prod.mk.inj he).2
      subst e
      exact (hv ha).symm
  have par (hb : T.b = C.ρ) (e : ℕ) (he : (C.ρ,e) ∈ T.φ₀) : e%2 = T.n%2 := by
    have h := T.parity e (by rw [hb]; exact he)
    simp only [Nat.even_iff] at h
    omega
  have pn (hb : T.b = C.ρ) : T.n%2 = C.d%2 := (par hb _ (C.mem _ le_rfl dt rfl)).symm
  have pred (hd' : 2 < C.d) : (C.ρ,C.d-2) ∈ S.param σ :=
    back _ _ (.inr (by omega)) (hc.1.resolve_left (by omega))
  have bound (hb : T.b = C.ρ) (hnd : T.n < C.d) :
      (T.b,C.d-2) ∈ S.param σ ∧ T.n ≤ C.d-2 := by
    have := pn hb
    exact ⟨by rw [hb]; exact pred (by omega), by omega⟩
  refine ⟨?_,?_,?_⟩
  · intro hlt hch
    let k := upperNeighbor (S.param σ) T.b T.n
    change T.n < k at hlt
    have non : (upperLengths (S.param σ) T.b T.n).Nonempty := by
      by_contra h
      simp [k,upperNeighbor,h] at hlt
    obtain ⟨hk,_,hmin⟩ := upperNeighbor_spec non
    change (T.b,k) ∈ S.param σ at hk
    change ∀ e, (T.b,e) ∈ S.param σ → T.n ≤ e → k ≤ e at hmin
    have away : T.b ≠ C.ρ ∨ k < C.d := by
      by_cases hb : T.b = C.ρ
      · right
        have hk' : (C.ρ,k) ∈ S.param σ := by rw [← hb]; exact hk
        have ho := sub _ _ hk'
        have hpk := (par hb _ ho).trans (pn hb)
        have hkt : k < C.t := lt_of_le_of_ne (le_of_not_gt (fun h => C.absent _ h hpk ho))
          (fun h => top (h ▸ hk'))
        by_cases hnd : T.n < C.d
        · have := hmin _ (bound hb hnd).1 (bound hb hnd).2
          omega
        · have hn' : (T.b,T.n) ∈ S.param σ := by
            rw [hb]; exact survive _ (by omega) (by omega) (pn hb)
          exact absurd (hmin _ hn' le_rfl) hlt.not_ge
      · exact Or.inl hb
    have cut (e : ℕ) (he : e ≤ k) := away.imp_right (he.trans_lt ·)
    have hu : ∃ e, (T.b,e) ∈ T.φ₀ ∧ T.n ≤ e := ⟨k, sub _ _ hk,hlt.le⟩
    obtain ⟨hu',hnu,hmin'⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr hu)
    have hle : T.dUp ≤ k := hmin' _ (sub _ _ hk) hlt.le
    have heq : T.dUp = k := le_antisymm hle (hmin _ ((same _ (cut _ hle)).mpr hu') hnu)
    have h0 : S.chain T.b k ((k-T.n)/2) T.σ₀ ≠ none := by
      refine transfer hS hk (by omega) ?_ (fun e he => by rw [T.param₀]; exact same _ (cut e he))
        (fun e he => gen _ (cut e he)) hch
      intro i hi hi' hi''
      have := hmin _ hi'' (by omega)
      omega
    have h1 := hI.upper π hπ hu (by rw [heq]; exact hlt) (by rw [heq]; exact h0)
    rw [heq] at h1
    refine transfer hS ((T.mem_param π).mpr (Or.inl (sub _ _ hk))) (by omega) ?_
      (fun e he => mem' e (cut e he)) (fun e he => gen' e (cut e he)) h1
    intro i hi hi' hi''
    rcases (T.mem_param π).mp hi'' with hi'' | hi''
    · have := hmin _ ((same _ (cut _ (Nat.sub_le ..))).mpr hi'') (by omega)
      omega
    · have := (Prod.mk.inj hi'').2
      omega
  · intro hex hlt
    by_cases hb : T.b = C.ρ
    · have hnd : C.d ≤ T.n := le_of_not_gt (fun h =>
        (hlt _ (bound hb h).1).not_ge (bound hb h).2)
      have hdt : C.d < C.t := lt_of_le_of_ne dt (fun eq => hex ⟨hb,eq.symm,hnd⟩)
      have htn : C.t ≤ T.n := by
        by_contra! h
        exact lt_irrefl _ (hlt T.n (by rw [hb]; exact survive _ hnd h (pn hb)))
      have ht : (T.b,C.t-2) ∈ S.param σ := by
        rw [hb]; exact survive _ (by omega) (by omega) (by omega)
      have hlow := (lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr
        ⟨_,ht,hlt _ ht⟩)).2.2 _ ht (hlt _ ht)
      have hc' := hdesc hb hdt htn
      let l := (T.n - lowerNeighbor (S.param σ) T.b T.n)/2
      let m := (T.n - (C.t-2))/2
      have hlm : m = l + (m-l) := by unfold l m; omega
      change S.chain T.b T.n m τ ≠ none at hc'
      rw [hlm, DerivativeSystem.chain_add] at hc'
      intro h
      rw [h] at hc'
      exact hc' rfl
    · exact lower hS T π hI hπ (fun e => same e (.inl hb))
        (fun e => mem' e (.inl hb)) (fun e => gen' e (.inl hb)) hlt
  · intro ho hempty
    apply hv
    left
    intro hb
    have := pn hb
    rw [Nat.even_iff] at ho
    exact hempty _ (by rw [hb]; exact pred (by omega))

end Langlands.Endoscopy.CoTempered
