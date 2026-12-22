import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-! # Eigenvalues of matrices with weighted valuation bounds -/

namespace Langlands.WeightedValuationEigenvalue

/-- If every entry `A c c'` has valuation at least `d + w c' - w c`, then every
eigenvalue of `A` has valuation at least `d`. -/
theorem le_eigenvalue {K : Type*} [Field K] (ω : AddValuation K (WithTop ℝ)) {n : Type*}
    [Fintype n] (A : Matrix n n K) (w : n → ℝ) (d : ℝ)
    (hA : ∀ c c', ((d + w c' - w c : ℝ) : WithTop ℝ) ≤ ω (A c c'))
    {u : n → K} (hu : u ≠ 0) {μ : K} (h : A.mulVec u = μ • u) :
    ((d : ℝ) : WithTop ℝ) ≤ ω μ := by
  classical
  obtain ⟨c₁, hc₁⟩ : ∃ c, u c ≠ 0 := by
    by_contra hne
    exact hu (funext fun c => not_not.mp fun hc => hne ⟨c, hc⟩)
  let f : n → WithTop ℝ := fun c => ω (u c) + (w c : WithTop ℝ)
  have hne : (Finset.univ : Finset n).Nonempty := ⟨c₁, Finset.mem_univ _⟩
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_min_image Finset.univ f hne
  have hf₁ : f c₁ ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨(ω.ne_top_iff).mpr hc₁, WithTop.coe_ne_top⟩
  have hf₀ : f c₀ ≠ ⊤ := ne_top_of_le_ne_top hf₁ (hc₀ c₁ (Finset.mem_univ _))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ω (u c₀) = r := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (WithTop.add_ne_top.mp hf₀).1
    exact ⟨r, hr.symm⟩
  have hterm : ∀ c', ((d + r : ℝ) : WithTop ℝ) ≤ ω (A c₀ c' * u c') := by
    intro c'
    rw [AddValuation.map_mul]
    calc ((d + r : ℝ) : WithTop ℝ) = ((d - w c₀ : ℝ) : WithTop ℝ) + f c₀ := by
          simp only [f, hr]
          rw [← WithTop.coe_add, ← WithTop.coe_add]
          congr 1
          ring
      _ ≤ ((d - w c₀ : ℝ) : WithTop ℝ) + f c' := add_le_add le_rfl (hc₀ c' (Finset.mem_univ _))
      _ = ((d + w c' - w c₀ : ℝ) : WithTop ℝ) + ω (u c') := by
          simp only [f]
          rw [add_comm (ω (u c')), ← add_assoc, ← WithTop.coe_add]
          congr 2
          ring
      _ ≤ ω (A c₀ c') + ω (u c') := add_le_add (hA c₀ c') le_rfl
  have hrow : ((d + r : ℝ) : WithTop ℝ) ≤ ω (A.mulVec u c₀) := by
    simp only [Matrix.mulVec, dotProduct]
    exact AddValuation.map_le_sum ω (fun c' _ => hterm c')
  rw [h, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul, hr, WithTop.coe_add] at hrow
  exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp hrow

/-- A lower bound for the valuation of an additive map on a generating family
holds on the whole group. -/
theorem le_of_span {K : Type*} [Field K] (ω : AddValuation K (WithTop ℝ)) {M : Type*}
    [AddCommGroup M] (f : M →ₗ[ℤ] K) {ι : Type*} (e : ι → M)
    (he : Submodule.span ℤ (Set.range e) = ⊤) {d : WithTop ℝ}
    (h : ∀ i, d ≤ ω (f (e i))) (m : M) : d ≤ ω (f m) := by
  let S : AddSubgroup M :=
    { carrier := {m | d ≤ ω (f m)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact le_trans (le_min ha hb) (ω.map_add _ _)
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg, AddValuation.map_neg] at ha ⊢
        exact ha }
  have hS : Submodule.span ℤ (Set.range e) ≤ S.toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [he] at hS
  exact hS (Submodule.mem_top (x := m))

end Langlands.WeightedValuationEigenvalue
