import Langlands.Endoscopy.CoTempered.InitialRecoveryOnSupport
import Langlands.Endoscopy.CoTempered.InitialRebuildProof
import Langlands.Endoscopy.CoTempered.InitialExchangeProof
import Langlands.Endoscopy.CoTempered.InitialReductionProof

/-! # Standard data from the initial derivative calculation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe u v a
namespace Recovery
variable {W : Type u} {U : Type a} {S : DerivativeSystem.{u,v} W} {j : S.Rep ↪ U}
    {a : Equiv.Perm U} {D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)}
    {I : W → Module.End ℕ (U →₀ ℕ)} {res : U → S.Rep} {seg : U → Multiset (W × ℤ × ℕ)}
    {φ : Multiset (W × ℕ)} {b : W} {σ τ : S.Rep}

private theorem support_step {F : Module.End ℕ (U →₀ ℕ)} {q : U} {v : U →₀ ℕ}
    (h : F v q ≠ 0) : ∃ p, v p ≠ 0 ∧ F (single p 1) q ≠ 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp at h
  | add x y hx hy =>
    by_cases h₁ : F x q = 0
    · rw [map_add, Finsupp.add_apply, h₁, zero_add] at h
      obtain ⟨p,hp,ht⟩ := hy h
      exact ⟨p,by rw [Finsupp.add_apply]; omega,ht⟩
    obtain ⟨p,hp,ht⟩ := hx h₁
    exact ⟨p,by rw [Finsupp.add_apply]; omega,ht⟩
  | single p n =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact ⟨p,by rw [single_eq_same]; exact left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

private theorem restrict_power {F : Module.End ℕ (U →₀ ℕ)} {pair : Multiset (W × ℕ)}
    (H : ∀ t, PairRestriction S j t F pair) (k : ℕ) (t : S.Rep) :
    PairRestriction S j t (F ^ k) (k • pair) := by
  induction k with
  | zero =>
    intro q h
    simp only [pow_zero, Module.End.one_apply] at h
    have hq : q = j t := by by_contra hn; exact h (single_eq_of_ne hn)
    exact ⟨t,hq.symm,by simp,by simp⟩
  | succ k ih =>
    intro q h
    rw [pow_succ', Module.End.mul_apply] at h
    obtain ⟨p,hp,hq⟩ := support_step h
    obtain ⟨s,rfl,h₁,g₁⟩ := ih p hp
    obtain ⟨r,hr,h₂,g₂⟩ := H s q hq
    refine ⟨r,hr,by rw [h₂,h₁,add_assoc,succ_nsmul],fun c d hd => ?_⟩
    rw [g₂ _ _ (by rw [h₁]; exact Multiset.mem_add.mpr (.inl hd)),g₁ _ _ hd]

private theorem transport_ascent (b : W) (h : ∀ d, 1 ≤ d → AubertDerivative a (D b d) (D' b d))
    (k y : ℕ) : AubertDerivative a (ascentJacquet D b k y) (ascentJacquet D' b k y) := by
  induction y with
  | zero => exact fun v => (h 1 le_rfl).power k v
  | succ y ih =>
    rw [ascentJacquet,ascentJacquet]
    exact AubertDerivative.comp ih (h (2*y+3) (by omega))

/-- Aubert duality intertwines the ordered products of Jacquet operators. -/
theorem transport (l : List W) (h : ∀ b ∈ l, ∀ d, 1 ≤ d → AubertDerivative a (D b d) (D' b d)) :
    AubertDerivative a (initialProcess D φ l) (initialProcess D' φ l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons b l ih =>
    rw [initialProcess,initialProcess]
    exact AubertDerivative.comp (ih fun c hc => h c (List.mem_cons_of_mem b hc))
      (transport_ascent b (h b (by simp)) _ _)

private theorem outside (φ : Multiset (W × ℕ)) {l : List W} (hb : b ∉ l) (d : ℕ) :
    (∑ c ∈ l.toFinset, initialLoss φ c).count (b,d) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro h
  obtain ⟨c,hc,hmem⟩ := Multiset.mem_sum.mp h
  have hne : c ≠ b := fun he => hb (he ▸ List.mem_toFinset.mp hc)
  by_cases he : c ∈ initialEven φ <;>
    simp [initialLoss, he, Multiset.mem_replicate, Ne.symm hne] at hmem

variable (K : InitialStandardStep S j a D' I res seg)
    (R : InitialRecoveryRulesOnSupport S j a D D' I (S.param σ)) (hr : InitialReduced S σ)
    (ho : ∀ b d, (b,1) ∈ S.param σ → (b,d) ∈ S.param σ → Odd d)

include R hr ho in
private theorem reduce (l : List W) (hl : l.Nodup) (hm : ∀ b ∈ l, b ∈ initialOnes (S.param σ)) :
    ∃ τ m, 0 < m ∧
      initialProcess D' (S.param σ) l (single (a (j σ)) 1) = single (a (j τ)) m ∧
      S.param τ + (∑ b ∈ l.toFinset, initialLoss (S.param σ) b) = S.param σ ∧
      (∀ c d, (c,d) ∈ S.param τ → S.gen τ c d =
        if c ∈ l ∧ c ∈ initialEven (S.param σ) then -S.gen σ c d else S.gen σ c d) ∧
      (∀ b ∈ l, (S.param τ).count (b,1) ≤ 1) ∧ InitialReduced S τ := by
  obtain ⟨t,m,hpos,hJ,H⟩ := initialReduction S j D R.criterion R.full σ l hl
    (fun b h => mem_initialOnes.mp (hm b h)) (fun b h => R.zero b (hm b h)) ho hr
  have h := transport (φ := S.param σ) l (fun b hb => R.transport b (hm b hb)) (single (j σ) 1)
  rw [hJ,aubertAction_single,aubertAction_single] at h
  exact ⟨t,m,hpos,h.symm,H⟩

private theorem units (φ : Multiset (W × ℕ)) (b : W) :
    φ.count (b,1) / 2 - (if 0 < initialHeight φ b then 1 else 0) = initialUnits φ b := by
  by_cases he : b ∈ initialEven φ <;> simp [initialHeight,initialUnits,initialPositive,he]

include K R hr ho in
private theorem undo (l : List W) (hl : l.Nodup) (hm : ∀ b ∈ l, b ∈ initialOnes (S.param σ))
    (τ : S.Rep) (m : ℕ) (hpos : 0 < m)
    (hJ : initialProcess D' (S.param σ) l (single (a (j σ)) 1) = single (a (j τ)) m)
    (h1 : ∀ b ∈ l, (S.param τ).count (b,1) ≤ 1) (hτ : InitialReduced S τ) :
    seg (a (j σ)) = seg (a (j τ)) +
        (∑ b ∈ l.toFinset, initialSegment b (initialHeight (S.param σ) b)) ∧
    S.param (res (a (j σ))) = S.param (res (a (j τ))) +
        (∑ b ∈ l.toFinset, Multiset.replicate (2 * initialUnits (S.param σ) b) (b,1)) ∧
    ∀ c d, (c,d) ∈ S.param (res (a (j τ))) →
      S.gen (res (a (j σ))) c d = S.gen (res (a (j τ))) c d := by
  induction l generalizing τ m with
  | nil =>
    have he : σ = τ := by
      apply j.injective
      apply a.injective
      by_contra hn
      have h := DFunLike.congr_fun hJ (a (j σ))
      simp [initialProcess,single_eq_of_ne hn] at h
    subst τ
    simp
  | cons b l ih =>
    obtain ⟨hb,hn⟩ := List.nodup_cons.mp hl
    have hm' : ∀ c ∈ l, c ∈ initialOnes (S.param σ) := fun c hc => hm c (List.mem_cons_of_mem b hc)
    have hb' := hm b (by simp)
    obtain ⟨r,n,hnpos,hK,hp,_,h1',hr'⟩ := reduce R hr ho l hn hm'
    obtain ⟨hs,hp',hg⟩ := ih hn hm' r n hnpos hK h1' hr'
    have hc (d) : (S.param r).count (b,d) = (S.param σ).count (b,d) := by
      conv => rhs; rw [← hp, Multiset.count_add, outside _ hb, add_zero]
    have hmem (d) : (b,d) ∈ S.param r ↔ (b,d) ∈ S.param σ := by
      rw [← Multiset.count_pos,← Multiset.count_pos,hc]
    have hz := R.zero b hb' r hr' ((hmem _).mpr (mem_initialOnes.mp hb'))
      (fun d hd => ho b d (mem_initialOnes.mp hb') ((hmem d).mp hd))
    rw [hc 1] at hz
    obtain ⟨_,_,_,_,_,_,hzero⟩ := hz
    have hz' := ((R.transport b hb' 1 le_rfl).power_zero_iff _ _).mp hzero
    rw [initialProcess, Module.End.mul_apply, hK] at hJ
    obtain ⟨hseg,hi⟩ := K.step r τ b _ _ n m hr' hτ ((hmem _).mpr (mem_initialOnes.mp hb'))
      (fun d hd => ho b d (mem_initialOnes.mp hb') ((hmem d).mp hd))
      (h1 b (by simp)) hnpos hpos hz' hJ
    rw [units] at hi
    obtain ⟨q,hq,hpar,hgen⟩ := restrict_power (R.restrict b hb') _ _ _ hi
    obtain rfl := j.injective hq
    rw [Multiset.nsmul_replicate,Nat.mul_comm _ 2] at hpar
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hb),Finset.sum_insert (by simpa using hb)]
    refine ⟨by rw [hs,hseg,add_assoc],by rw [hp',hpar,add_assoc],?_⟩
    intro c d hd
    rw [hg _ _ (by rw [hpar]; exact Multiset.mem_add.mpr (.inl hd)),hgen _ _ hd]

private theorem ones_bound {l : List W}
    (hp : S.param τ + (∑ b ∈ l.toFinset, initialLoss (S.param σ) b) = S.param σ)
    (h1 : ∀ b ∈ l, (S.param τ).count (b,1) ≤ 1) (c : W)
    (hc : c ∈ initialOnes (S.param σ) → c ∈ l) : (S.param τ).count (c,1) ≤ 1 := by
  by_cases h : 0 < (S.param τ).count (c,1)
  · apply h1 c (hc (mem_initialOnes.mpr ?_))
    rw [← hp]
    exact Multiset.mem_add.mpr (.inl (Multiset.count_pos.mp h))
  omega

include K R hr ho in
private theorem isolated (hb : b ∈ initialGaps (S.param σ)) :
    S.gen (res (a (j σ))) b 1 = -S.gen σ b 1 := by
  obtain ⟨he,hp⟩ := Finset.mem_sdiff.mp hb
  have hy : initialY (S.param σ) b = 0 := Nat.eq_zero_of_not_pos
    (fun h => hp (Finset.mem_filter.mpr ⟨he,h⟩))
  obtain ⟨hmem,heven⟩ := mem_initialEven.mp he
  have hbo := mem_initialOnes.mpr hmem
  let l := ((initialOnes (S.param σ)).erase b).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hn : b ∉ l := by simp [l]
  have hm : ∀ c ∈ l, c ∈ initialOnes (S.param σ) := by
    intro c hc
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hc)).2
  obtain ⟨t,m,hpos,hJ,hpar,hgen,h1,ht⟩ := reduce R hr ho l hl hm
  obtain ⟨_,_,hg⟩ := undo K R hr ho l hl hm t m hpos hJ h1 ht
  have hc (d) : (S.param t).count (b,d) = (S.param σ).count (b,d) := by
    conv => rhs; rw [← hpar, Multiset.count_add, outside _ hn, add_zero]
  have hb' : ∀ d, (b,d) ∈ S.param t → d = 1 := by
    intro d hd
    have hd' : (b,d) ∈ S.param σ := by rw [← Multiset.count_pos, ← hc]; exact Multiset.count_pos.mpr hd
    have hmax := (initialY_top ho he).2 d hd'
    obtain ⟨k,hk⟩ := ho b d hmem hd'
    omega
  have ho' : ∀ c, c ≠ b → (S.param t).count (c,1) ≤ 1 := by
    intro c hne
    exact ones_bound hpar h1 c (fun h => Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
  have hm' : (b,1) ∈ S.param t := by rw [← Multiset.count_pos, hc]; exact Multiset.count_pos.mpr hmem
  obtain ⟨τ,hτ,hp',he'⟩ := initialExchangeOnSupport S j a b _ _ R.criterion
    (R.restrict b hbo) (R.commute b hb) (R.split b hb) t hb' (Multiset.count_pos.mpr hm')
    (by rw [hc]; exact heven) ho' ht
  rw [← hτ,(K.tempered τ).1] at hg
  rw [hg b 1 (hp'.symm ▸ hm'),he',hgen _ _ hm',ite_eq_right (fun h => hn h.1)]

private theorem sum_segments (φ : Multiset (W × ℕ)) :
    (∑ b ∈ initialOnes φ, initialSegment b (initialHeight φ b)) = initialStandard φ := by
  have hf : (initialOnes φ).filter (· ∈ initialPositive φ) = initialPositive φ := by
    ext b
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => mem_initialOnes.mpr (mem_initialEven.mp (Finset.mem_filter.mp h).1).1
  unfold initialStandard
  conv => rhs; arg 1; rw [← hf]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases he : b ∈ initialEven φ <;> simp [initialSegment,initialHeight,initialPositive,he]

end Recovery

open Recovery in
/-- Conditional reconstruction of the multisegment, the residual parameter and
all residual generator values in the initial case. -/
theorem initialRecoveryOnSupport : InitialRecoveryOnSupportStatement.{u,v,a} := by
  intro W U S j a D D' I res seg K σ R hr ho
  let l := (initialOnes (S.param σ)).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hm : ∀ b ∈ l, b ∈ initialOnes (S.param σ) := fun b hb => Finset.mem_toList.mp hb
  obtain ⟨t,m,hpos,hJ,hpar,hgen,h1,ht⟩ := reduce R hr ho l hl hm
  obtain ⟨hs,hp,hg⟩ := undo K R hr ho l hl hm t m hpos hJ h1 ht
  have hdis : InitialDiscrete S t :=
    ⟨fun c => ones_bound hpar h1 c Finset.mem_toList.mpr, ht⟩
  have hf : l.toFinset = initialOnes (S.param σ) := by simp [l]
  rw [hf] at hpar
  obtain ⟨hrest,hsupp⟩ := initialRebuild _ _ ho hpar
  rw [K.fixed t hdis, (K.tempered t).2, zero_add, hf, sum_segments] at hs
  rw [K.fixed t hdis, (K.tempered t).1, hf, ← hrest] at hp
  rw [K.fixed t hdis, (K.tempered t).1] at hg
  refine ⟨hs,hp,fun b d hd => ?_⟩
  rw [hp] at hd
  by_cases hgap : b ∈ initialGaps (S.param σ) ∧ d = 1
  · obtain ⟨hb,rfl⟩ := hgap
    rw [ite_eq_left (Finset.mem_sdiff.mp hb).1]
    exact isolated K R hr ho hb
  have ht' := (hsupp b d).mpr ⟨hd,hgap⟩
  rw [hg _ _ ht',hgen _ _ ht']
  by_cases he : b ∈ initialEven (S.param σ)
  · have hb : b ∈ l := Finset.mem_toList.mpr (mem_initialOnes.mpr (mem_initialEven.mp he).1)
    simp [he,hb]
  simp [he]

/-- Specialization to recovery rules requiring a split at every isolated source. -/
theorem initialRecovery : InitialRecoveryStatement.{u,v,a} := by
  intro W U S j a D D' I res seg K σ R
  exact initialRecoveryOnSupport S j a D D' I res seg K σ
    ⟨R.criterion,R.full,R.zero,R.transport,R.restrict,R.commute,
      fun b hb => (R.split b hb).onSupport⟩

end Langlands.Endoscopy.CoTempered
