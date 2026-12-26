import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.DirectSum.Module

/-! # Bilinear forms adapted to a weight decomposition

Let `L` be the internal direct sum of subspaces `V a`, and let `D` be a bilinear form with
`D (V a) (V b) = 0` whenever `a + b ≠ 0`, where every nonzero `V a` with `a ≠ 0` is a line
indexed by an element of a set `R`. Then `D` vanishes if it vanishes on `V 0` and kills one
nonzero vector of each line `V a`, `a ∈ R`, against `V (-a)` (`eq_zero`); and `D` is
left-separating if it is separating on `V 0` and pairs each line `V a` nontrivially with
`V (-a)` (`separatingLeft`).
-/

noncomputable section

namespace Langlands.Algebra.WeightInvariantForm

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
  {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] {V : Λ → Submodule K L}

omit [AddCommGroup Λ] [DecidableEq Λ] in
/-- A vector of a line `V a` is a multiple of any nonzero vector of it. -/
theorem exists_smul_of_line {a : Λ} (hrank : Module.finrank K (V a) = 1) {e : L} (he : e ∈ V a)
    (he0 : e ≠ 0) {z : L} (hz : z ∈ V a) : ∃ c : K, c • e = z := by
  have he0' : (⟨e, he⟩ : V a) ≠ 0 := fun h => he0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hrank he0' ⟨z, hz⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- **Vanishing.** A form orthogonal between pieces whose indices do not add up to zero,
vanishing on the zero piece and on each root line against its opposite, is zero. -/
theorem eq_zero (hV : DirectSum.IsInternal V) (D : LinearMap.BilinForm K L)
    (horth : ∀ {a b : Λ} {x y : L}, x ∈ V a → y ∈ V b → a + b ≠ 0 → D x y = 0)
    (R : Set Λ) (hR : ∀ a, V a ≠ ⊥ → a = 0 ∨ a ∈ R)
    (hrank : ∀ a ∈ R, Module.finrank K (V a) = 1)
    (hroot : ∀ a ∈ R, ∃ e ∈ V a, e ≠ 0 ∧ ∀ f ∈ V (-a), D e f = 0)
    (h0 : ∀ x ∈ V 0, ∀ y ∈ V 0, D x y = 0) : D = 0 := by
  have hmem : ∀ z : L, z ∈ iSup V := fun z => by
    rw [hV.submodule_iSup_eq_top]
    exact Submodule.mem_top
  ext x y
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  refine Submodule.iSup_induction V (motive := fun x : L => ∀ y, D x y = 0) (hmem x) ?_
    (fun y => by rw [map_zero, LinearMap.zero_apply]) ?_ y
  · intro a z hz y
    refine Submodule.iSup_induction V (motive := fun y : L => D z y = 0) (hmem y) ?_
      (map_zero _) ?_
    · intro b w hw
      by_cases hab : a + b = 0
      · have hb : b = -a := eq_neg_of_add_eq_zero_right hab
        subst hb
        by_cases hVa : V a = ⊥
        · have : z = 0 := by simpa [hVa] using hz
          rw [this, map_zero, LinearMap.zero_apply]
        · rcases hR a hVa with h | h
          · subst h
            exact h0 z hz w (by simpa using hw)
          · obtain ⟨e, he, he0, hef⟩ := hroot a h
            obtain ⟨c, rfl⟩ := exists_smul_of_line (hrank a h) he he0 hz
            rw [map_smul, LinearMap.smul_apply, hef w hw, smul_zero]
      · exact horth hz hw hab
    · intro y₁ y₂ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
  · intro x₁ x₂ h₁ h₂ y
    rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- **Separation.** A form orthogonal between pieces whose indices do not add up to zero,
separating on the zero piece and pairing each root line nontrivially with its opposite,
is left-separating. -/
theorem separatingLeft (hV : DirectSum.IsInternal V) (D : LinearMap.BilinForm K L)
    (horth : ∀ {a b : Λ} {x y : L}, x ∈ V a → y ∈ V b → a + b ≠ 0 → D x y = 0)
    (R : Set Λ) (hR : ∀ a, V a ≠ ⊥ → a = 0 ∨ a ∈ R)
    (hrank : ∀ a ∈ R, Module.finrank K (V a) = 1)
    (hpair : ∀ a ∈ R, ∃ e ∈ V a, ∃ f ∈ V (-a), D e f ≠ 0)
    (h0 : ∀ x ∈ V 0, (∀ y ∈ V 0, D x y = 0) → x = 0) : D.SeparatingLeft := by
  classical
  intro x hx
  have hline : ∀ a ∈ R, ∀ z ∈ V a, (∀ f ∈ V (-a), D z f = 0) → z = 0 := by
    intro a ha z hz hzf
    obtain ⟨e, he, f, hf, hef⟩ := hpair a ha
    have he0 : e ≠ 0 := by
      rintro rfl
      exact hef (by rw [map_zero, LinearMap.zero_apply])
    obtain ⟨c, rfl⟩ := exists_smul_of_line (hrank a ha) he he0 hz
    have h1 := hzf f hf
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [(mul_eq_zero.mp h1).resolve_right hef, zero_smul]
  have htop : x ∈ iSup V := by
    rw [hV.submodule_iSup_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hgx⟩ := (Submodule.mem_iSup_iff_exists_finsupp V x).mp htop
  have hcomp : ∀ a ∈ R, g a = 0 := by
    intro a ha
    apply hline a ha (g a) (hg a)
    intro f hf
    have hsum : D x f = D (g a) f := by
      rw [← hgx, Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_single a (fun b _ hb => ?_) (fun ha' => ?_)
      · refine horth (hg b) hf ?_
        intro h
        apply hb
        rw [← sub_eq_add_neg] at h
        exact sub_eq_zero.mp h
      · rw [Finsupp.notMem_support_iff.mp ha', map_zero, LinearMap.zero_apply]
    rw [← hsum]
    exact hx f
  have hx0 : x ∈ V 0 := by
    rw [← hgx]
    refine Submodule.finsuppSum_mem _ _ _ _ fun a _ => ?_
    by_cases ha0 : a = 0
    · exact ha0 ▸ hg a
    · by_cases hVa : V a = ⊥
      · have : g a = 0 := by simpa [hVa] using hg a
        rw [this]
        exact (V 0).zero_mem
      · rcases hR a hVa with h | h
        · exact absurd h ha0
        · rw [hcomp a h]
          exact (V 0).zero_mem
  exact h0 x hx0 fun y _ => hx y

/-- A symmetric left-separating form is nondegenerate. -/
theorem nondegenerate_of_separatingLeft {D : LinearMap.BilinForm K L}
    (hD : LinearMap.BilinForm.IsSymm D) (h : D.SeparatingLeft) : D.Nondegenerate :=
  ⟨h, fun y hy => h y fun x => by rw [hD.eq]; exact hy x⟩

end Langlands.Algebra.WeightInvariantForm
