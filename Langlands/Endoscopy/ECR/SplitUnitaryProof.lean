import Langlands.Endoscopy.ECR.SplitUnitary

/-! # Persistence and multiplicities of a split pair under unitary induction -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open CoTempered Finsupp
open scoped Classical

variable {U W : Type*} {F A : Module.End ℕ (U →₀ ℕ)}

/-- Commute one derivative past a positive power of induction. -/
theorem UnitaryDerivative.inductionPower {c : ℕ} (H : UnitaryDerivative F A c)
    (n : ℕ) (v : U →₀ ℕ) :
    F ((A ^ (n+1)) v) = (A ^ (n+1)) (F v) + ((n+1)*c) • (A ^ n) v := by
  induction n with
  | zero => simpa using H.commute v
  | succ n ih =>
    rw [pow_succ' A (n+1), Module.End.mul_apply, H.commute, ih, map_add, map_smul,
      Module.End.mul_apply, ← Module.End.mul_apply A (A ^ n), ← pow_succ', add_assoc,
      ← add_smul, Nat.succ_mul (n+1)]

/-- Induction powers separate classes having the same derivative. -/
theorem UnitaryDerivative.eq_of_pow_eq {c : ℕ} (H : UnitaryDerivative F A c) (hc : 0 < c)
    {v w : U →₀ ℕ} (hf : F v = F w) {n : ℕ} (ha : (A ^ n) v = (A ^ n) w) : v = w := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have h := congrArg F ha
    rw [H.inductionPower, H.inductionPower, hf, add_right_inj] at h
    apply ih
    ext u
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.succ_pos n) hc)
    simpa only [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun h u

variable {S : DerivativeSystem W} {j : S.Rep ↪ U} {b : W} {r x y : S.Rep}
    (L : UnitaryLine S j F A (Multiset.replicate 2 (b,1)) 2)
    (R : ∀ t, PairRestriction S j t A (Multiset.replicate 2 (b,1)))
include L R

private theorem continueMember (x : S.Rep) (hx : Multiset.replicate 2 (b,1) ≤ S.param x)
    (l : ℕ) : ∃ σ, (A ^ l) (single (j x) 1) = single (j σ) 1 ∧
      S.param σ = S.param x + Multiset.replicate (2*l) (b,1) ∧
      ∀ c d, (c,d) ∈ S.param x → S.gen σ c d = S.gen x c d := by
  induction l with
  | zero => exact ⟨x, by simp, by simp, fun _ _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨t,ht,hp,hg⟩ := ih
    obtain ⟨u,hu⟩ : ∃ u, A (single (j t) 1) u ≠ 0 := by
      by_contra! h
      have hz := L.rule.commute (single (j t) 1)
      have ha : A (single (j t) 1) = 0 := Finsupp.ext h
      rw [ha, map_zero] at hz
      have he := DFunLike.congr_fun hz (j t)
      simp at he
    obtain ⟨σ,rfl,hs,hg'⟩ := R t u hu
    have ha := L.repeated t σ (hx.trans (by rw [hp]; exact Multiset.le_add_right _ _))
      (single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))
    refine ⟨σ, by rw [pow_succ', Module.End.mul_apply, ht, ha], ?_, ?_⟩
    · rw [hs,hp,add_assoc,← Multiset.replicate_add,Nat.mul_succ]
    · exact fun c d h => (hg' c d (by rw [hp]; exact Multiset.subset_add_left h)).trans (hg c d h)

private theorem continueSplit (hr : ¬Multiset.replicate 2 (b,1) ≤ S.param r)
    (hs : A (single (j r) 1) = single (j x) 1 + single (j y) 1)
    (hx : single (j r) 1 ≤ F (single (j x) 1)) (hy : single (j r) 1 ≤ F (single (j y) 1))
    (l : ℕ) : ∃ σ, SplitUnitaryBranch S j F A b r x l σ := by
  obtain ⟨hp,hg⟩ := (R r).member (σ := x) (by rw [hs]; exact fun _ => Nat.le_add_right _ _)
  obtain ⟨σ,ha,hs',hg'⟩ := continueMember L R x (by rw [hp]; exact Multiset.le_add_left _ _) l
  have hpar : S.param σ = S.param r + Multiset.replicate (2 * (l+1)) (b,1) := by
    rw [hs',hp,add_assoc,← Multiset.replicate_add,Nat.mul_succ,add_comm 2]
  have hf := L.rule.after_split (L.reduced r hr) hs hx hy l
  rw [ha] at hf
  refine ⟨σ,ha,hpar,?_,?_,hg',hf,?_⟩
  · rw [← Multiset.le_count_iff_replicate_le] at hr
    rw [hpar,Multiset.count_add,Multiset.count_replicate_self]
    omega
  · exact fun c d h => (hg' c d (by rw [hp]; exact Multiset.subset_add_left h)).trans (hg c d h)
  · rw [pow_succ' F (l+1),Module.End.mul_apply,hf]
    have hz := congrArg (fun v => ((l+1).factorial * 2^l) • v) (L.reduced r hr)
    simpa only [← map_smul, smul_single, smul_eq_mul, mul_one, smul_zero] using hz

omit L R in
theorem splitUnitary : SplitUnitaryStatement := by
  intro W U S j F A b L R r x y hr hne hs hx hy l
  obtain ⟨σ,hσ⟩ := continueSplit L R hr hs hx hy l
  obtain ⟨τ,hτ⟩ := continueSplit L R hr (hs.trans (add_comm _ _)) hy hx l
  refine ⟨σ,τ,?_,?_,hσ,hτ,?_⟩
  · rintro rfl
    obtain ⟨h,h'⟩ := L.rule.split (L.reduced r hr) hs hx hy
    have he := L.rule.eq_of_pow_eq L.pos (h.trans h'.symm) (hσ.induced.trans hτ.induced.symm)
    have hv := DFunLike.congr_fun he (j x)
    simp [single_eq_of_ne (j.injective.ne hne)] at hv
  · rw [pow_succ A,Module.End.mul_apply,hs,map_add,hσ.induced,hτ.induced]
  · simpa only [smul_single,smul_eq_mul,mul_one] using
      L.rule.whole (single (j r) 1) (L.reduced r hr) (l+1)

end Langlands.Endoscopy.ECR
