import Langlands.Endoscopy.ECR.IntegralPowers

/-! # Removing independent pairs of ends -/

noncomputable section
namespace Langlands.Endoscopy.ECR.GradedDerivative

universe u v w
variable {V : ℕ → Type u} [∀ n, AddCommGroup (V n)] {d : ℕ}
    (D : ∀ j : ℕ, V (d+j+d) →ₗ[ℤ] V j)
    {I : Type v} {J : Type w} [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) (m : ℕ) (x : Finset I → Finset J → ∀ n, V n)

/-- At the rank determined by the remaining ends, remove one on each side.
Only balanced subsets of the initial sets enter. -/
def PairRule : Prop :=
  ∀ s ⊆ S, ∀ t ⊆ T, s.card = t.card → ∀ j, d+j+d = m + 2*d*s.card →
    D j (x s t (d+j+d)) = ∑ i ∈ s, ∑ l ∈ t, x (s.erase i) (t.erase l) j

variable {D S T m x}

namespace PairRule

/-- After exhausting both sides, any further operators act on the empty state. -/
theorem power_add (h : PairRule D S T m x) {s : Finset I} {t : Finset J}
    (hs : s ⊆ S) (ht : t ⊆ T) {k n : ℕ} (hsk : s.card = k) (htk : t.card = k)
    (hn : n = m + 2*d*k) (a b : ℕ) :
    power D (a+k) b n (x s t n) = (k.factorial ^ 2) • power D a b m (x ∅ ∅ m) := by
  induction k generalizing s t n with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hn
    subst n
    simp [Finset.card_eq_zero.mp hsk,Finset.card_eq_zero.mp htk]
  | succ k ih =>
    rw [Nat.mul_succ] at hn
    have he : n = d+(m+2*d*k)+d := by omega
    subst he
    rw [← Nat.add_assoc a k 1, power_succ, LinearMap.comp_apply,
      h s hs t ht (hsk.trans htk.symm) _ (by rw [hsk,Nat.mul_succ]; omega)]
    simp only [map_sum]
    calc
      _ = ∑ _i ∈ s, ∑ _l ∈ t, (k.factorial ^ 2) • power D a b m (x ∅ ∅ m) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l hl => ?_
        exact ih ((Finset.erase_subset i s).trans hs) ((Finset.erase_subset l t).trans ht)
          (by rw [Finset.card_erase_of_mem hi,hsk,Nat.add_sub_cancel])
          (by rw [Finset.card_erase_of_mem hl,htk,Nat.add_sub_cancel]) rfl
      _ = _ := by
        rw [Finset.sum_const,Finset.sum_const,hsk,htk,smul_smul,smul_smul,
          Nat.factorial_succ,mul_pow,sq (k+1)]

theorem top (h : PairRule D S T m x) {k n : ℕ} (hs : S.card = k) (ht : T.card = k)
    (hn : n = m + 2*d*k) : power D k m n (x S T n) = (k.factorial ^ 2) • x ∅ ∅ m := by
  simpa only [Nat.zero_add,power_self,LinearMap.id_apply] using
    h.power_add (Finset.Subset.refl S) (Finset.Subset.refl T) hs ht hn 0 m

/-- All orders strictly above the number of pairs vanish at every target rank. -/
theorem above (h : PairRule D S T m x) {k n : ℕ} (hs : S.card = k) (ht : T.card = k)
    (hn : n = m + 2*d*k) {a : ℕ} (ha : k < a) (b : ℕ) : power D a b n (x S T n) = 0 := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le ha
  rw [show a = c+1+k by omega, h.power_add (Finset.Subset.refl S) (Finset.Subset.refl T) hs ht hn]
  by_cases he : m = b + 2*d*(c+1)
  · rw [Nat.mul_succ] at he
    have hm : m = d+(b+2*d*c)+d := by omega
    subst hm
    rw [power_succ,LinearMap.comp_apply,
      h ∅ (Finset.empty_subset S) ∅ (Finset.empty_subset T) rfl _ (by simp),
      Finset.sum_empty,map_zero,smul_zero]
  · rw [power_zero D (c+1) b m he,LinearMap.zero_apply,smul_zero]

end PairRule
end Langlands.Endoscopy.ECR.GradedDerivative
