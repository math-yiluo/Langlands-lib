import Langlands.Endoscopy.Weighted.StableTower
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Descent of stable sums by congruences at large primes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Filter

/-- The error at each sufficiently large prime lies, after multiplication by
an integer prime to it, in that prime times a fixed finitely generated group. -/
def PrimeDescent (f : ℕ → ℂ) (x : ℂ) : Prop :=
  ∃ B : Submodule ℤ ℂ, B.FG ∧ ∀ᶠ ℓ in atTop, Nat.Prime ℓ →
    ∃ t : ℕ, ℓ.Coprime t ∧ ∃ b ∈ B, t • (f ℓ - x) = ℓ • b

namespace PrimeDescent
variable {f g : ℕ → ℂ} {x y : ℂ}

theorem const (x : ℂ) : PrimeDescent (fun _ => x) x := by
  refine ⟨⊥, Submodule.fg_bot, Eventually.of_forall fun ℓ _ => ?_⟩
  exact ⟨1, Nat.coprime_one_right _, 0, Submodule.zero_mem _, by simp⟩

theorem congr (h : PrimeDescent f x) (he : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → f ℓ = g ℓ) :
    PrimeDescent g x := by
  obtain ⟨B, hB, hf⟩ := h
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, hf] with ℓ e h hℓ
  rw [← e hℓ]
  exact h hℓ

theorem sub (hf : PrimeDescent f x) (hg : PrimeDescent g y) :
    PrimeDescent (fun ℓ => f ℓ - g ℓ) (x - y) := by
  obtain ⟨B, hB, hf⟩ := hf
  obtain ⟨C, hC, hg⟩ := hg
  refine ⟨B ⊔ C, hB.sup hC, ?_⟩
  filter_upwards [hf, hg] with ℓ hf hg hℓ
  obtain ⟨t, ht, b, hb, he⟩ := hf hℓ
  obtain ⟨s, hs, c, hc, hd⟩ := hg hℓ
  refine ⟨t * s, ht.mul_right hs, s • b - t • c, Submodule.sub_mem _
    (Submodule.mem_sup_left (B.nsmul_mem hb _)) (Submodule.mem_sup_right (C.nsmul_mem hc _)), ?_⟩
  rw [show f ℓ - g ℓ - (x - y) = f ℓ - x - (g ℓ - y) by abel, smul_sub,
    mul_smul, smul_comm t s, he, mul_smul, hd, smul_sub, smul_comm s ℓ, smul_comm t ℓ]

theorem add (hf : PrimeDescent f x) (hg : PrimeDescent g y) :
    PrimeDescent (fun ℓ => f ℓ + g ℓ) (x + y) := by
  simpa using hf.sub ((const 0).sub hg)

theorem mul (hf : PrimeDescent f x) (hg : PrimeDescent g y) :
    PrimeDescent (fun ℓ => f ℓ * g ℓ) (x * y) := by
  obtain ⟨B, hB, hf⟩ := hf
  obtain ⟨C, hC, hg⟩ := hg
  let B' := B ⊔ Submodule.span ℤ {x}
  let C' := C ⊔ Submodule.span ℤ {y}
  refine ⟨B' * C', (hB.sup (Submodule.fg_span_singleton x)).mul
    (hC.sup (Submodule.fg_span_singleton y)), ?_⟩
  filter_upwards [hf, hg] with ℓ hf hg hℓ
  obtain ⟨t, ht, b, hb, he⟩ := hf hℓ
  obtain ⟨s, hs, c, hc, hd⟩ := hg hℓ
  have hx : x ∈ B' := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hy : y ∈ C' := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hft : t • f ℓ ∈ B' := by
    rw [smul_sub, sub_eq_iff_eq_add] at he
    rw [he]
    exact B'.add_mem (B'.nsmul_mem (Submodule.mem_sup_left hb) _) (B'.nsmul_mem hx _)
  refine ⟨t * s, ht.mul_right hs, (t • f ℓ) * c + b * (s • y), Submodule.add_mem _
    (Submodule.mul_mem_mul hft (Submodule.mem_sup_left hc))
    (Submodule.mul_mem_mul (Submodule.mem_sup_left hb) (C'.nsmul_mem hy _)), ?_⟩
  simp only [nsmul_eq_mul, Nat.cast_mul] at he hd ⊢
  linear_combination ((s : ℂ) * y) * he + ((t : ℂ) * f ℓ) * hd

theorem mul_left (hf : PrimeDescent f x) (c : ℂ) :
    PrimeDescent (fun ℓ => c * f ℓ) (c * x) := (const c).mul hf

/-- Congruent finite counts give descent for their reciprocals when the
base count is positive. The counts need no uniform upper bound. -/
theorem inv_nat {n : ℕ → ℕ} {a : ℕ} (ha : 0 < a)
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → n ℓ ≡ a [MOD ℓ]) :
    PrimeDescent (fun ℓ => (n ℓ : ℂ)⁻¹) (a : ℂ)⁻¹ := by
  let B := Submodule.span ℤ {(1 : ℂ)}
  refine ⟨B, Submodule.fg_span_singleton _, ?_⟩
  filter_upwards [h, eventually_gt_atTop a] with ℓ h hlt hp
  have hn := h hp
  have hna : ¬ ℓ ∣ a := Nat.not_dvd_of_pos_of_lt ha hlt
  have hnn : ¬ ℓ ∣ n ℓ := fun hd => hna
    (Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hn
  have hmem : (k : ℂ) ∈ B := by
    simpa using B.smul_mem k (show (1 : ℂ) ∈ B from Submodule.subset_span (by simp))
  refine ⟨n ℓ * a, (hp.coprime_iff_not_dvd.mpr hnn).mul_right
    (hp.coprime_iff_not_dvd.mpr hna), k, hmem, ?_⟩
  have hnz : n ℓ ≠ 0 := fun he => hnn (by rw [he]; exact dvd_zero _)
  have hn' : (n ℓ : ℂ) ≠ 0 := by exact_mod_cast hnz
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hk' : (a : ℂ) - n ℓ = (ℓ : ℂ) * k := by exact_mod_cast hk
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, ← hk']
  field_simp

theorem sum {ι : Type*} [Fintype ι] {f : ℕ → ι → ℂ} {x : ι → ℂ}
    (h : ∀ i, PrimeDescent (fun ℓ => f ℓ i) (x i)) :
    PrimeDescent (fun ℓ => ∑ i, f ℓ i) (∑ i, x i) := by
  classical
  suffices ∀ s : Finset ι, PrimeDescent (fun ℓ => ∑ i ∈ s, f ℓ i) (∑ i ∈ s, x i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- No uniform bound on the depth of the tower is needed. -/
theorem stable {α : Type*} (T : StableTower α) {f : ℕ → α → ℂ} {x : α → ℂ}
    (h : ∀ i, PrimeDescent (fun ℓ => f ℓ i) (x i)) (i : α) :
    PrimeDescent (fun ℓ => T.stable (f ℓ) i) (T.stable x i) := by
  induction i using (measure T.dim).wf.induction with
  | h i ih =>
    simp only [T.stable_eq (i := i)]
    exact (h i).sub (sum (f := fun ℓ s => (T.index i s : ℂ)⁻¹ * T.stable (f ℓ) (T.child i s))
      (x := fun s => (T.index i s : ℂ)⁻¹ * T.stable x (T.child i s))
      fun s => (ih (T.child i s) (T.decrease i s)).mul_left _)

/-- Enlarge the group by the proposed value and test one integral coordinate
at a prime larger than its absolute value. -/
theorem eq_zero (h : PrimeDescent (fun _ => 0) x) : x = 0 := by
  obtain ⟨B, hB, h⟩ := h
  let D := B ⊔ Submodule.span ℤ {x}
  let : Module.Finite ℤ D := Module.Finite.iff_fg.mpr (hB.sup (Submodule.fg_span_singleton _))
  let e := Module.Free.chooseBasis ℤ D
  let z : D := ⟨x, Submodule.mem_sup_right (Submodule.subset_span (by simp))⟩
  suffices z = 0 from congrArg Subtype.val this
  apply e.repr.injective
  rw [map_zero]
  ext i
  change e.repr z i = 0
  by_contra hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨ℓ, hℓ, hp⟩ := Nat.exists_infinite_primes (max N ((e.repr z i).natAbs + 1))
  obtain ⟨t, ht, b, hb, he⟩ := hN ℓ (le_max_left _ _ |>.trans hℓ) hp
  let w : D := ⟨b, Submodule.mem_sup_left hb⟩
  have hd : t • (-z) = ℓ • w := Subtype.ext (by simpa using he)
  have hc := congrArg (fun a => (e.repr a i).natAbs) hd
  simp only [map_nsmul, map_neg, Finsupp.smul_apply, Finsupp.neg_apply, nsmul_eq_mul,
    Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at hc
  have hdv := ht.dvd_of_dvd_mul_left ⟨_, hc⟩
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdv))
    ((le_max_right _ _).trans hℓ)

theorem unique (hf : PrimeDescent f x) (hg : PrimeDescent g y)
    (he : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → f ℓ = g ℓ) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero
  exact (hf.sub hg).congr (he.mono fun _ h hp => sub_eq_zero.mpr (h hp))

end PrimeDescent
end Langlands.Endoscopy.Weighted
