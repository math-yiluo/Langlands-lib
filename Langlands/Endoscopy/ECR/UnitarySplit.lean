import Langlands.Endoscopy.ECR.UnitaryLine

/-! # Exact multiplicities of the highest untwisted derivative

`UnitaryLine.highest` bounds the multiplicity `m` of the divided highest
derivative by `0 < m ≤ c ^ k`. The exact value depends on the first unitary
induction from the residual packet member: if it is irreducible then
`m = c ^ k`; if it has two summands, both detected by reciprocity, and
`c = 2`, then `m = 2 ^ (k-1)` on each tempered summand.
-/

noncomputable section
namespace Langlands.Endoscopy.ECR
open CoTempered Finsupp
open scoped Classical

/-- Every first unitary induction from a member with parameter `φ` is a sum
of two summands, and the inducing class lies in the derivative of each. -/
def SplitStart {W U : Type*} (S : DerivativeSystem W) (j : S.Rep ↪ U)
    (F A : Module.End ℕ (U →₀ ℕ)) (φ : Multiset (W × ℕ)) : Prop :=
  ∀ r, S.param r = φ → ∃ p q, A (single (j r) 1) = single p 1 + single q 1 ∧
    single (j r) 1 ≤ F (single p 1) ∧ single (j r) 1 ≤ F (single q 1)

/-- Every first unitary induction from a member with parameter `φ` is
irreducible. -/
def IrreducibleStart {W U : Type*} (S : DerivativeSystem W) (j : S.Rep ↪ U)
    (A : Module.End ℕ (U →₀ ℕ)) (φ : Multiset (W × ℕ)) : Prop :=
  ∀ r, S.param r = φ → ∃ p, A (single (j r) 1) = single p 1

namespace UnitaryLine
variable {W U : Type*} {S : DerivativeSystem W} {j : S.Rep ↪ U}
    {F A : Module.End ℕ (U →₀ ℕ)} {pair φ : Multiset (W × ℕ)} {c : ℕ}
    (H : UnitaryLine S j F A pair c) {σ : S.Rep}
include H

/-- The branch calculation of `UnitaryLine.branch` with a prescribed value `m`
of the first divided derivative on every first induction from parameter `φ`. -/
theorem branch_of_first (hφ : ¬pair ≤ φ) {m : ℕ}
    (hfirst : ∀ t τ, S.param t = φ → single (j τ) 1 ≤ A (single (j t) 1) →
      single (j t) 1 ≤ F (single (j τ) 1) → F (single (j τ) 1) = single (j t) m)
    (k : ℕ) (hp : S.param σ = φ + (k+1) • pair) :
    ∃ r, S.param r = φ ∧ (∀ b d, (b,d) ∈ φ → S.gen r b d = S.gen σ b d) ∧
      single (j σ) 1 ≤ (A ^ (k+1)) (single (j r) 1) ∧
      (F ^ (k+1)) (single (j σ) 1) = ((k+1).factorial * (c ^ k * m)) • single (j r) 1 := by
  induction k generalizing σ with
  | zero =>
    rw [zero_add,one_smul] at hp
    obtain ⟨t,ht,hg,ha,hf⟩ := H.step hp
    exact ⟨t,ht,hg,by simpa using ha,by simpa [smul_single] using hfirst t σ ht ha hf⟩
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc] at hp
    obtain ⟨t,ht,hg,ha,_⟩ := H.step hp
    have he := H.repeated t σ (by rw [ht,succ_nsmul,← add_assoc]; exact Multiset.le_add_left _ _) ha
    obtain ⟨r,hr,hg',hi,hf⟩ := ih ht
    refine ⟨r,hr,fun b d h => (hg' b d h).trans (hg b d (Multiset.subset_add_left h)),?_,?_⟩
    · obtain ⟨v,hv⟩ := exists_add_of_le hi
      rw [pow_succ' A,Module.End.mul_apply,hv,map_add,he]
      exact fun _ => Nat.le_add_right _ _
    · have hx := H.rule.iterate (H.reduced r (hr ▸ hφ)) hf 1
      rw [pow_one,he,pow_one,← mul_assoc c,← pow_succ'] at hx
      exact hx

omit H in
/-- If every first induction from parameter `φ` splits into two summands
detected by reciprocity and `c = 2`, the first divided derivative of each
summand is the inducing class with coefficient one. -/
theorem first_of_split (H : UnitaryLine S j F A pair 2) (hφ : ¬pair ≤ φ)
    (hs : SplitStart S j F A φ) (t τ : S.Rep) (ht : S.param t = φ)
    (ha : single (j τ) 1 ≤ A (single (j t) 1)) (_ : single (j t) 1 ≤ F (single (j τ) 1)) :
    F (single (j τ) 1) = single (j t) 1 := by
  obtain ⟨p,q,he,hp,hq⟩ := hs t ht
  obtain ⟨h1,h2⟩ := H.rule.split (H.reduced t (ht ▸ hφ)) he hp hq
  have hm : j τ = p ∨ j τ = q := by
    by_contra hn
    push Not at hn
    have h := ha (j τ)
    simp [he, Ne.symm hn.1, Ne.symm hn.2] at h
  rcases hm with h | h <;> rw [h] <;> assumption

omit H in
/-- If every first induction from parameter `φ` is irreducible, the first
divided derivative is `c` times the inducing class. -/
theorem first_of_irreducible (H : UnitaryLine S j F A pair c) (hφ : ¬pair ≤ φ)
    (hi : IrreducibleStart S j A φ) (t τ : S.Rep) (ht : S.param t = φ)
    (ha : single (j τ) 1 ≤ A (single (j t) 1)) (_ : single (j t) 1 ≤ F (single (j τ) 1)) :
    F (single (j τ) 1) = single (j t) c := by
  obtain ⟨p,he⟩ := hi t ht
  have hc := H.rule.commute (single (j t) 1)
  rw [he,H.reduced t (ht ▸ hφ),map_zero,zero_add,smul_single,smul_eq_mul,mul_one] at hc
  have hp : j τ = p := by
    by_contra hn
    have h := ha (j τ)
    simp [he, Ne.symm hn] at h
  rw [hp,hc]

omit H in
/-- Split first induction: on each tempered summand reached through `k ≥ 1`
inductions, the divided derivative of order `k` has multiplicity `2 ^ (k-1)`. -/
theorem highest_split (H : UnitaryLine S j F A pair 2) (hφ : ¬pair ≤ φ)
    (hs : SplitStart S j F A φ) {k : ℕ} (hk : 0 < k) (hp : S.param σ = φ + k • pair) :
    ∃ r, S.param r = φ ∧ (∀ b d, (b,d) ∈ φ → S.gen r b d = S.gen σ b d) ∧
      single (j σ) 1 ≤ (A ^ k) (single (j r) 1) ∧
      (F ^ k) (single (j σ) 1) = single (j r) (k.factorial * 2 ^ (k-1)) ∧
      (F ^ (k+1)) (single (j σ) 1) = 0 := by
  obtain ⟨k,rfl⟩ : ∃ l, k = l + 1 := ⟨k-1, by omega⟩
  obtain ⟨r,hr,hg,hi,hf⟩ := H.branch_of_first hφ (H.first_of_split hφ hs) k hp
  refine ⟨r,hr,hg,hi,?_,?_⟩
  · simpa [smul_single] using hf
  · rw [pow_succ',Module.End.mul_apply,hf,map_smul,H.reduced r (hr ▸ hφ),smul_zero]

omit H in
/-- Irreducible first induction: the divided derivative of order `k` has
multiplicity `c ^ k`. -/
theorem highest_irreducible (H : UnitaryLine S j F A pair c) (hφ : ¬pair ≤ φ)
    (hi : IrreducibleStart S j A φ) (k : ℕ) (hp : S.param σ = φ + k • pair) :
    ∃ r, S.param r = φ ∧ (∀ b d, (b,d) ∈ φ → S.gen r b d = S.gen σ b d) ∧
      single (j σ) 1 ≤ (A ^ k) (single (j r) 1) ∧
      (F ^ k) (single (j σ) 1) = single (j r) (k.factorial * c ^ k) ∧
      (F ^ (k+1)) (single (j σ) 1) = 0 := by
  cases k with
  | zero =>
    rw [zero_smul,add_zero] at hp
    exact ⟨σ,hp,fun _ _ _ => rfl,by simp,by simp,by simpa using H.reduced σ (hp ▸ hφ)⟩
  | succ k =>
    obtain ⟨r,hr,hg,hi',hf⟩ := H.branch_of_first hφ (H.first_of_irreducible hφ hi) k hp
    refine ⟨r,hr,hg,hi',?_,?_⟩
    · rw [hf,smul_single,smul_eq_mul,mul_one,pow_succ]
    · rw [pow_succ',Module.End.mul_apply,hf,map_smul,H.reduced r (hr ▸ hφ),smul_zero]

omit H in
/-- Multiplicity one when `c = 1`, the case of a non-self-conjugate-dual block. -/
theorem highest_one (H : UnitaryLine S j F A pair 1) (hφ : ¬pair ≤ φ) (k : ℕ)
    (hp : S.param σ = φ + k • pair) :
    ∃ r, S.param r = φ ∧ (∀ b d, (b,d) ∈ φ → S.gen r b d = S.gen σ b d) ∧
      single (j σ) 1 ≤ (A ^ k) (single (j r) 1) ∧
      (F ^ k) (single (j σ) 1) = single (j r) k.factorial ∧
      (F ^ (k+1)) (single (j σ) 1) = 0 := by
  obtain ⟨r,m,hr,hg,hi,hm,hc,hf,hz⟩ := H.highest hφ k hp
  have h1 : m = 1 := by rw [one_pow] at hc; omega
  subst h1
  exact ⟨r,hr,hg,hi,by simpa using hf,hz⟩

omit H in
/-- The decomposition of a parameter used by `UnitaryLine.selfDual`. -/
theorem selfDual_param [DecidableEq W] (b : W) (P : Multiset (W × ℕ)) :
    P = (P - Multiset.replicate (2 * (P.count (b,1) / 2)) (b,1)) +
        (P.count (b,1) / 2) • Multiset.replicate 2 (b,1) ∧
      ¬Multiset.replicate 2 (b,1) ≤ P - Multiset.replicate (2 * (P.count (b,1) / 2)) (b,1) := by
  constructor
  · rw [Multiset.nsmul_replicate,Nat.mul_comm (P.count (b,1) / 2)]
    exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp (by omega))).symm
  · rw [← Multiset.le_count_iff_replicate_le,Multiset.count_sub,Multiset.count_replicate_self]
    omega

omit H in
/-- Self-conjugate-dual block whose first induction splits: each tempered
summand has multiplicity `2 ^ (k-1)`, where `2k` is the even part of the
multiplicity of the block. -/
theorem selfDual_split [DecidableEq W] (b : W)
    (L : UnitaryLine S j F A (Multiset.replicate 2 (b,1)) 2) (σ : S.Rep) :
    let k := (S.param σ).count (b,1) / 2
    let φ := S.param σ - Multiset.replicate (2*k) (b,1)
    SplitStart S j F A φ → 0 < k →
    ∃ r, S.param r = φ ∧ (∀ a d, (a,d) ∈ φ → S.gen r a d = S.gen σ a d) ∧
      single (j σ) 1 ≤ (A ^ k) (single (j r) 1) ∧
      (F ^ k) (single (j σ) 1) = single (j r) (k.factorial * 2 ^ (k-1)) ∧
      (F ^ (k+1)) (single (j σ) 1) = 0 := by
  intro k φ hs hk
  obtain ⟨hp,hφ⟩ := selfDual_param b (S.param σ)
  exact L.highest_split hφ hs hk hp

omit H in
/-- Self-conjugate-dual block whose first induction is irreducible: the
multiplicity is `2 ^ k`. -/
theorem selfDual_irreducible [DecidableEq W] (b : W)
    (L : UnitaryLine S j F A (Multiset.replicate 2 (b,1)) 2) (σ : S.Rep) :
    let k := (S.param σ).count (b,1) / 2
    let φ := S.param σ - Multiset.replicate (2*k) (b,1)
    IrreducibleStart S j A φ →
    ∃ r, S.param r = φ ∧ (∀ a d, (a,d) ∈ φ → S.gen r a d = S.gen σ a d) ∧
      single (j σ) 1 ≤ (A ^ k) (single (j r) 1) ∧
      (F ^ k) (single (j σ) 1) = single (j r) (k.factorial * 2 ^ k) ∧
      (F ^ (k+1)) (single (j σ) 1) = 0 := by
  intro k φ hi
  obtain ⟨hp,hφ⟩ := selfDual_param b (S.param σ)
  exact L.highest_irreducible hφ hi k hp

end UnitaryLine
end Langlands.Endoscopy.ECR
