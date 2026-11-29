import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Abel

/-! # Bracket identities for extremal Lie elements -/

namespace Langlands.Lie

universe u v

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An extremal element has all its double adjoint brackets along its own span. -/
def IsExtremal (R : Type u) [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
    (x : L) : Prop :=
  ∃ c : L →ₗ[R] R, ∀ y, ⁅x, ⁅x, y⁆⁆ = c y • x

theorem extremal_bracket_pair {x : L} {c : L →ₗ[R] R}
    (hx : ∀ y, ⁅x, ⁅x, y⁆⁆ = c y • x) (y z : L) :
    (2 : R) • ⁅⁅x, z⁆, ⁅x, y⁆⁆ = c y • ⁅x, z⁆ - c z • ⁅x, y⁆ - c ⁅y, z⁆ • x := by
  have hsum : c ⁅y, z⁆ • x =
      c y • ⁅x, z⁆ + ⁅⁅x, y⁆, ⁅x, z⁆⁆ + (⁅⁅x, y⁆, ⁅x, z⁆⁆ - c z • ⁅x, y⁆) := by
    calc
      _ = ⁅x, ⁅x, ⁅y, z⁆⁆⁆ := (hx _).symm
      _ = _ := by
        rw [leibniz_lie x y z, lie_add, leibniz_lie x ⁅x, y⁆ z, leibniz_lie x y ⁅x, z⁆,
          hx y, hx z, smul_lie, lie_smul, ← lie_skew y x, smul_neg, sub_eq_add_neg]
  rw [← lie_skew ⁅x, y⁆ ⁅x, z⁆] at hsum
  rw [two_smul, hsum]
  abel

theorem extremal_bracket_triple {x : L} {c : L →ₗ[R] R}
    (hx : ∀ y, ⁅x, ⁅x, y⁆⁆ = c y • x) (y z : L) :
    (2 : R) • ⁅x, ⁅y, ⁅z, x⁆⁆⁆ = c z • ⁅x, y⁆ + c y • ⁅x, z⁆ - c ⁅y, z⁆ • x := by
  have h : ⁅x, ⁅y, ⁅z, x⁆⁆⁆ = ⁅⁅x, z⁆, ⁅x, y⁆⁆ + c z • ⁅x, y⁆ := by
    rw [← lie_skew z x, lie_neg, lie_neg, leibniz_lie x y ⁅x, z⁆, hx z, lie_smul,
      ← lie_skew y x, smul_neg, ← lie_skew ⁅x, y⁆ ⁅x, z⁆]
    abel
  rw [h, smul_add, extremal_bracket_pair hx y z, two_smul R (c z • ⁅x, y⁆)]
  abel

/-- The two bracket identities follow from the double-bracket property. -/
def ExtremalLieIdentitiesStatement : Prop :=
  ∀ (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) (c : L →ₗ[R] R), (∀ y, ⁅x, ⁅x, y⁆⁆ = c y • x) → ∀ y z : L,
    ((2 : R) • ⁅⁅x, z⁆, ⁅x, y⁆⁆ = c y • ⁅x, z⁆ - c z • ⁅x, y⁆ - c ⁅y, z⁆ • x) ∧
      ((2 : R) • ⁅x, ⁅y, ⁅z, x⁆⁆⁆ = c z • ⁅x, y⁆ + c y • ⁅x, z⁆ - c ⁅y, z⁆ • x)

theorem extremalLieIdentities : ExtremalLieIdentitiesStatement.{u, v} := by
  intro R L _ _ _ x c hx y z
  exact ⟨extremal_bracket_pair hx y z, extremal_bracket_triple hx y z⟩

theorem extremal_functional_lie_eq_zero_of_commute {k : Type u} [Field k] [LieAlgebra k L]
    {x y : L} {c : L →ₗ[k] k} (hx0 : x ≠ 0)
    (hx : ∀ z, ⁅x, ⁅x, z⁆⁆ = c z • x) (hxy : ⁅x, y⁆ = 0) (z : L) : c ⁅y, z⁆ = 0 := by
  have hcy : c y = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_right hx0
    simpa only [hxy, lie_zero] using (hx y).symm
  have h := extremal_bracket_pair hx y z
  simp only [hxy, lie_zero, smul_zero, hcy, zero_smul, sub_zero, zero_sub] at h
  exact (smul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_right hx0

/-- The extremal coefficients are symmetric on pairs of nonzero extremal elements. -/
theorem extremal_functional_symm {k : Type u} [Field k] [LieAlgebra k L]
    {x y : L} {c d : L →ₗ[k] k} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ z, ⁅x, ⁅x, z⁆⁆ = c z • x) (hy : ∀ z, ⁅y, ⁅y, z⁆⁆ = d z • y) :
    c y = d x := by
  by_cases hxy : ⁅x, y⁆ = 0
  · have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew y x, hxy, neg_zero]
    have hc : c y • x = 0 := by rw [← hx y, hxy, lie_zero]
    have hd : d x • y = 0 := by rw [← hy x, hyx, lie_zero]
    rw [(smul_eq_zero_iff_left hx0).mp hc, (smul_eq_zero_iff_left hy0).mp hd]
  · apply smul_left_injective k hxy
    calc
      c y • ⁅x, y⁆ = ⁅⁅x, ⁅x, y⁆⁆, y⁆ := by rw [hx y, smul_lie]
      _ = ⁅x, ⁅⁅x, y⁆, y⁆⁆ := by rw [leibniz_lie x ⁅x, y⁆ y, lie_self, add_zero]
      _ = ⁅x, ⁅y, ⁅y, x⁆⁆⁆ := by
        rw [← lie_skew ⁅x, y⁆ y, ← lie_skew y x]
        simp only [lie_neg]
      _ = d x • ⁅x, y⁆ := by rw [hy x, lie_smul]

end Langlands.Lie
