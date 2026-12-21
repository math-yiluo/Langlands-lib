import Langlands.Stabilization.Geometric.AdmissibleTranslate
import Langlands.Stabilization.Geometric.CentralTranslateProof
import Mathlib.Algebra.Algebra.Bilinear

/-! # Separating translates on each multiplier orbit -/

set_option autoImplicit false

universe u v w t

namespace Langlands.Stabilization.Geometric

/-- Pull back to the left regular representation of the multiplier algebra
at a single test. Orders need only be uniform on that orbit. -/
theorem admissibleTranslate
    (E : Type u) [AddCommGroup E] [Module ℂ E] (X : Set E)
    (A : Type v) [Ring A] [Algebra ℂ A] (ρ : A →ₐ[ℂ] Module.End ℂ E)
    (Z : Type w) (D : Z → E →ₗ[ℂ] ℂ)
    (hpres : ∀ f ∈ X, ∀ U : A, ρ U f ∈ X)
    (hfinite : ∀ f ∈ X, {z | ∃ U : A, D z (ρ U f) ≠ 0}.Finite)
    (hsep : ∀ f ∈ X, ∀ z y : Z, z ≠ y →
      ∃ (T : A) (a b : ℂ) (m n : ℕ), (∀ U : A, Commute T U) ∧ a ≠ b ∧
        (∀ U : A, D z (ρ ((T - a • 1) ^ m * U) f) = 0) ∧
        (∀ U : A, D y (ρ ((T - b • 1) ^ n * U) f) = 0))
    (hzero : ∀ f ∈ X, (∑ᶠ z, D z f) = 0) :
    AdmissibleTranslateStatement.{u, v, w, t} E X A ρ Z D hpres hfinite hsep hzero := by
  have vanish (z : Z) (f : E) (hf : f ∈ X) : D z f = 0 := by
    let L := Algebra.lmul ℂ A
    let ev : A →ₗ[ℂ] E := (LinearMap.applyₗ f).comp ρ.toLinearMap
    let d : Z → Unit → A →ₗ[ℂ] ℂ := fun y _ => (D y).comp ev
    let c : Z → Unit →₀ ℂ := fun _ => Finsupp.single () 1
    have hc (y : Z) : () ∈ (c y).support := by simp [c]
    have fin (W : A) :
        {y | ∃ T : L.range, ∃ j ∈ (c y).support, d y j (T.val W) ≠ 0}.Finite := by
      refine (hfinite f hf).subset ?_
      rintro y ⟨T, j, _, hy⟩
      exact ⟨T.val W, hy⟩
    have sep (x y : Z) (hne : x ≠ y) :
        ∃ (T : L.range) (a b : ℂ) (m n : ℕ), (∀ U : L.range, Commute T U) ∧ a ≠ b ∧
          (∀ j ∈ (c x).support, ∀ W : A, d x j (((T.val - a • 1) ^ m) W) = 0) ∧
          (∀ j ∈ (c y).support, ∀ W : A, d y j (((T.val - b • 1) ^ n) W) = 0) := by
      obtain ⟨T, a, b, m, n, hT, hab, ha, hb⟩ := hsep f hf x y hne
      have shift (r : ℂ) (k : ℕ) : (L T - r • 1) ^ k = L ((T - r • 1) ^ k) := by
        rw [map_pow, map_sub, map_smul, map_one]
      refine ⟨⟨L T, T, rfl⟩, a, b, m, n, ?_, hab, ?_, ?_⟩
      · rintro ⟨_, U, rfl⟩
        exact Subtype.ext ((hT U).map L).eq
      · intro j _ W
        change d x j (((L T - a • 1) ^ m) W) = 0
        rw [shift]
        exact ha W
      · intro j _ W
        change d y j (((L T - b • 1) ^ n) W) = 0
        rw [shift]
        exact hb W
    -- The isolating operator at the identity gives an admissible test.
    obtain ⟨Q, keep, kill⟩ := (centralTranslate A Z Unit L.range d c fin sep).1 z 1
    have hz : D z (ρ (Q.val 1) f) = D z (ρ 1 f) := keep () (hc z)
    rw [map_one ρ, Module.End.one_apply] at hz
    have h := hzero _ (hpres f hf (Q.val 1))
    rw [finsum_eq_single (fun y => D y (ρ (Q.val 1) f)) z
      (fun y hy => kill y hy () (hc y)), hz] at h
    exact h
  refine ⟨vanish, ?_⟩
  intro z J B c hB hc
  apply hB.finsuppLinearCombination_injective
  rw [map_zero]
  funext f
  exact (hc f).symm.trans (vanish z f.val f.property)

end Langlands.Stabilization.Geometric
