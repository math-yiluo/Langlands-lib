import Langlands.Analysis.ExponentialPolynomialLeadingVanishing

/-! # Uniqueness of absolute exponential-polynomial series on a real ray -/

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι : Type*}

/-- Every real-part superlevel set of the exponents with nonzero coefficient
polynomial is finite. -/
def HasFiniteExponentSuperlevels (p : ι → ℂ[X]) (z : ι → ℂ) : Prop :=
  ∀ b : ℝ, {i | p i ≠ 0 ∧ b ≤ (z i).re}.Finite

/-- An absolutely summable exponential-polynomial series of bounded degree with
distinct active exponents and finite real-part superlevel sets has unique coefficients
on a real half-line. -/
theorem eq_zero_of_eventually_hasSum_exponentialPolynomial_zero
    (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (hfinite : HasFiniteExponentSuperlevels p z)
    (hinj : InjOn z {i | p i ≠ 0}) (hdegree : ∀ i, (p i).natDegree ≤ d)
    (hs : ∀ᶠ t : ℝ in atTop,
      (Summable fun i => ‖(p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖) ∧
        HasSum (fun i => (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))) 0) :
    ∀ i, p i = 0 := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := h
  let b := (z i).re - 1
  let S : Set ι := {j | p j ≠ 0 ∧ b ≤ (z j).re}
  have hS : S.Finite := hfinite b
  have hiS : i ∈ S := ⟨hi, sub_le_self _ zero_le_one⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image hS.toFinset (fun k => (z k).re)
    ⟨i, hS.mem_toFinset.mpr hiS⟩
  let m := (z j).re
  have hm : (z i).re ≤ m := hmax i (hS.mem_toFinset.mpr hiS)
  let B : Set ι := {k | p k ≠ 0 ∧ (z k).re = m}
  have hB : B.Finite := hS.subset fun k hk => ⟨hk.1, hk.2 ▸ (hiS.2.trans hm)⟩
  have hjB : j ∈ B := ⟨(hS.mem_toFinset.mp hj).1, rfl⟩
  let L := hS.toFinset.filter fun k => (z k).re < m
  let gaps := insert 1 (L.image fun k => m - (z k).re)
  let δ := gaps.min' (Finset.insert_nonempty _ _)
  have hδ : 0 < δ := by
    have hmem : δ ∈ gaps := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨k, hk, hδk⟩ := Finset.mem_image.mp he
      rw [← hδk]
      exact sub_pos.mpr (Finset.mem_filter.mp hk).2
  have hδ₁ : δ ≤ 1 := Finset.min'_le gaps 1 (Finset.mem_insert_self _ _)
  let w (k : ι) := z k - (m : ℂ)
  have hgap (k : ι) (hk : p k ≠ 0) (hkB : k ∉ B) : (w k).re ≤ -δ := by
    change (z k - (m : ℂ)).re ≤ -δ
    rw [Complex.sub_re, Complex.ofReal_re]
    by_cases hkS : b ≤ (z k).re
    · have hkm := hmax k (hS.mem_toFinset.mpr ⟨hk, hkS⟩)
      have hkL : k ∈ L := Finset.mem_filter.mpr
        ⟨hS.mem_toFinset.mpr ⟨hk, hkS⟩, lt_of_le_of_ne hkm fun he => hkB ⟨hk, he⟩⟩
      have hδk : δ ≤ m - (z k).re := Finset.min'_le gaps _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkL))
      linarith
    · have hkb := lt_of_not_ge hkS
      dsimp [b] at hkb
      linarith
  have hshift : ∀ᶠ t : ℝ in atTop,
      (Summable fun k => ‖(p k).eval (t : ℂ) * Complex.exp (w k * (t : ℂ))‖) ∧
        HasSum (fun k => (p k).eval (t : ℂ) * Complex.exp (w k * (t : ℂ))) (0 : ℂ) := by
    filter_upwards [hs] with t ht
    let a := Complex.exp (-(m : ℂ) * (t : ℂ))
    have hterm (k : ι) :
        (p k).eval (t : ℂ) * Complex.exp (w k * (t : ℂ)) =
          a * ((p k).eval (t : ℂ) * Complex.exp (z k * (t : ℂ))) := by
      change (p k).eval (t : ℂ) * Complex.exp ((z k - (m : ℂ)) * (t : ℂ)) = _
      rw [sub_mul, sub_eq_add_neg, Complex.exp_add, ← neg_mul]
      dsimp only [a]
      ring
    simp only [hterm]
    exact ⟨by simpa only [norm_mul] using ht.1.mul_left ‖a‖,
      by simpa only [smul_eq_mul, mul_zero] using ht.2.const_smul a⟩
  have hw : InjOn w B := by
    intro k hk l hl hkl
    apply hinj hk.1 hl.1
    change z k - (m : ℂ) = z l - (m : ℂ) at hkl
    linear_combination hkl
  have hneutral (k : ι) (hk : k ∈ B) : (w k).re = 0 := by
    change (z k - (m : ℂ)).re = 0
    rw [Complex.sub_re, Complex.ofReal_re, hk.2, sub_self]
  exact hjB.1 (exponentialPolynomialLeadingVanishing p w d (fun _ => 0) hB hw hneutral
    hδ hgap hdegree hshift tendsto_const_nhds j hjB)

end Langlands.Analysis
