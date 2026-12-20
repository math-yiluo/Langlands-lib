import Langlands.Endoscopy.ECR.UnitaryDerivative
import Langlands.Endoscopy.ECR.PairRestriction

/-! # The highest untwisted derivative of a tempered packet member -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open CoTempered Finsupp
open scoped Classical

/-- Data at one unitary cuspidal line. `pair` records a length-one block
and its conjugate dual. `repeated` applies only after both already occur. -/
structure UnitaryLine {W U : Type*} (S : DerivativeSystem W) (j : S.Rep ↪ U)
    (F A : Module.End ℕ (U →₀ ℕ)) (pair : Multiset (W × ℕ)) (c : ℕ) : Prop where
  rule : UnitaryDerivative F A c
  pos : 0 < c
  reduced : ∀ σ, ¬pair ≤ S.param σ → F (single (j σ) 1) = 0
  remove : ∀ σ, pair ≤ S.param σ → ∃ t, single (j σ) 1 ≤ A (single (j t) 1) ∧
    single (j t) 1 ≤ F (single (j σ) 1) ∧ PairRestriction S j t A pair
  repeated : ∀ t σ, pair ≤ S.param t → single (j σ) 1 ≤ A (single (j t) 1) →
    A (single (j t) 1) = single (j σ) 1

namespace UnitaryLine
variable {W U : Type*} {S : DerivativeSystem W} {j : S.Rep ↪ U}
    {F A : Module.End ℕ (U →₀ ℕ)} {pair φ : Multiset (W × ℕ)} {c : ℕ}
    (H : UnitaryLine S j F A pair c) {σ : S.Rep}
include H

/-- Remove one pair and restrict the packet character. -/
theorem step (hp : S.param σ = φ + pair) :
    ∃ t, S.param t = φ ∧ (∀ b d, (b,d) ∈ φ → S.gen t b d = S.gen σ b d) ∧
      single (j σ) 1 ≤ A (single (j t) 1) ∧ single (j t) 1 ≤ F (single (j σ) 1) := by
  obtain ⟨t,ha,hf,hr⟩ := H.remove σ (by rw [hp]; exact Multiset.le_add_left _ _)
  obtain ⟨s,hs,he,hg⟩ := hr (j σ) (Nat.ne_of_gt (single_le_iff.mp ha))
  obtain rfl := j.injective hs
  have ht : S.param t = φ := add_right_cancel (he.symm.trans hp)
  rw [ht] at hg
  exact ⟨t,ht,fun b d h => (hg b d h).symm,ha,hf⟩

/-- The first induction can split. Each subsequent induction contributes
one more factor `c` to the divided derivative on a chosen branch. -/
theorem branch (hφ : ¬pair ≤ φ) (k : ℕ) (hp : S.param σ = φ + (k+1) • pair) :
    ∃ r m, S.param r = φ ∧ (∀ b d, (b,d) ∈ φ → S.gen r b d = S.gen σ b d) ∧
      single (j σ) 1 ≤ (A ^ (k+1)) (single (j r) 1) ∧ 0 < m ∧ m ≤ c ∧
      (F ^ (k+1)) (single (j σ) 1) = ((k+1).factorial * (c ^ k * m)) • single (j r) 1 := by
  induction k generalizing σ with
  | zero =>
    rw [zero_add,one_smul] at hp
    obtain ⟨t,ht,hg,ha,hf⟩ := H.step hp
    obtain ⟨m,hm,hc,he⟩ := H.rule.constituent (H.reduced t (ht ▸ hφ)) ha hf
    exact ⟨t,m,ht,hg,by simpa using ha,hm,hc,by simpa [smul_single] using he⟩
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc] at hp
    obtain ⟨t,ht,hg,ha,_⟩ := H.step hp
    have he := H.repeated t σ (by rw [ht,succ_nsmul,← add_assoc]; exact Multiset.le_add_left _ _) ha
    obtain ⟨r,m,hr,hg',hi,hm,hc,hf⟩ := ih ht
    refine ⟨r,m,hr,fun b d h => (hg' b d h).trans (hg b d (Multiset.subset_add_left h)),
      ?_,hm,hc,?_⟩
    · obtain ⟨v,hv⟩ := exists_add_of_le hi
      rw [pow_succ' A,Module.End.mul_apply,hv,map_add,he]
      exact fun _ => Nat.le_add_right _ _
    · have hx := H.rule.iterate (H.reduced r (hr ▸ hφ)) hf 1
      rw [pow_one,he,pow_one,← mul_assoc c,← pow_succ'] at hx
      exact hx

/-- Exact order, residual packet and character, and bounds on the
multiplicity in the divided derivative. -/
theorem highest (hφ : ¬pair ≤ φ) (k : ℕ) (hp : S.param σ = φ + k • pair) :
    ∃ r m, S.param r = φ ∧ (∀ b d, (b,d) ∈ φ → S.gen r b d = S.gen σ b d) ∧
      single (j σ) 1 ≤ (A ^ k) (single (j r) 1) ∧ 0 < m ∧ m ≤ c ^ k ∧
      (F ^ k) (single (j σ) 1) = single (j r) (k.factorial * m) ∧
      (F ^ (k+1)) (single (j σ) 1) = 0 := by
  cases k with
  | zero =>
    rw [zero_smul,add_zero] at hp
    exact ⟨σ,1,hp,fun _ _ _ => rfl,by simp,by decide,by simp,by simp,
      by simpa using H.reduced σ (hp ▸ hφ)⟩
  | succ k =>
    obtain ⟨r,m,hr,hg,hi,hm,hc,hf⟩ := H.branch hφ k hp
    refine ⟨r,c ^ k * m,hr,hg,hi,Nat.mul_pos (pow_pos H.pos _) hm,?_,?_,?_⟩
    · rw [pow_succ]; exact Nat.mul_le_mul_left _ hc
    · simpa [smul_single] using hf
    · rw [pow_succ',Module.End.mul_apply,hf,map_smul,H.reduced r (hr ▸ hφ),smul_zero]

omit H in
/-- For a self-conjugate-dual block the residual multiplicity is zero or one. -/
theorem selfDual [DecidableEq W] (b : W)
    (L : UnitaryLine S j F A (Multiset.replicate 2 (b,1)) 2) (σ : S.Rep) :
    let k := (S.param σ).count (b,1) / 2
    let φ := S.param σ - Multiset.replicate (2*k) (b,1)
    ∃ r m, S.param r = φ ∧ (∀ a d, (a,d) ∈ φ → S.gen r a d = S.gen σ a d) ∧
      single (j σ) 1 ≤ (A ^ k) (single (j r) 1) ∧ 0 < m ∧ m ≤ 2 ^ k ∧
      (F ^ k) (single (j σ) 1) = single (j r) (k.factorial * m) ∧
      (F ^ (k+1)) (single (j σ) 1) = 0 := by
  intro k φ
  apply L.highest (φ := φ) _ k
  · rw [Multiset.nsmul_replicate,Nat.mul_comm k]
    exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp (by dsimp [k]; omega))).symm
  · rw [← Multiset.le_count_iff_replicate_le]
    unfold φ
    rw [Multiset.count_sub,Multiset.count_replicate_self]
    dsimp [k]
    omega

end UnitaryLine
end Langlands.Endoscopy.ECR
