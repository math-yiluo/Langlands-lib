import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Length
import Mathlib.Tactic.Module

/-! # Two integral eigenspaces and their images in a residue quotient -/
noncomputable section
open Module Polynomial

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An operator killed by a split quadratic with relatively prime factors. -/
structure QuadraticOperator (f : End R M) (a b : R) : Prop where
  unit : IsUnit (a - b)
  equation : ∀ x, f (f x) - (a + b) • f x + (a * b) • x = 0

namespace QuadraticOperator
variable {f : End R M} {a b : R} (H : QuadraticOperator f a b)

include H in
theorem symm : QuadraticOperator f b a := by
  constructor
  · simpa using H.unit.neg
  · rw [add_comm b, mul_comm b]; exact H.equation

include H in
theorem isCompl : IsCompl (f.eigenspace a) (f.eigenspace b) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx hy => H.unit.smul_eq_zero.mp ?_
    rw [sub_smul, ← End.mem_eigenspace_iff.mp hx, ← End.mem_eigenspace_iff.mp hy, sub_self]
  · apply codisjoint_iff.mpr
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, hc⟩ := H.unit.exists_left_inv
    apply Submodule.mem_sup.mpr
    refine ⟨c • (f x - b • x), Submodule.smul_mem _ _ ?_, c • (a • x - f x),
      Submodule.smul_mem _ _ ?_, ?_⟩
    · rw [End.mem_eigenspace_iff, map_sub, map_smul, ← sub_eq_zero]
      convert H.equation x using 1
      module
    · rw [End.mem_eigenspace_iff, map_sub, map_smul, eq_comm, ← sub_eq_zero]
      convert H.equation x using 1
      module
    · rw [← smul_add, sub_add_sub_cancel', ← sub_smul, smul_smul, hc, one_smul]

end QuadraticOperator

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module R V]

/-- An integral operator, a quotient with residue scalars and the induced
operator on the linear dual of that quotient. -/
structure DualReduction (ρ : R →+* k) (f : End R M) (q : M →ₗ[R] V)
    (T : End k (Dual k V)) : Prop where
  onto : Function.Surjective q
  scalars : Function.Surjective ρ
  smul : ∀ (r : R) (v : V), ρ r • v = r • v
  action : ∀ (l : Dual k V) (x : M), T l (q x) = l (q (f x))

namespace DualReduction
variable {ρ : R →+* k} {f : End R M} {q : M →ₗ[R] V} {T : End k (Dual k V)}
    (D : DualReduction ρ f q T)

/-- Image of one integral eigenspace in the quotient. -/
def imageSpace (a : R) : Submodule k V where
  carrier := {v | ∃ x ∈ f.eigenspace a, q x = v}
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := D.scalars c
    exact ⟨r • x, Submodule.smul_mem _ _ hx, by rw [map_smul, D.smul]⟩

variable {a b : R}

theorem image_eval (l : Dual k V) {x : V} (hx : x ∈ D.imageSpace a) :
    T l x = ρ a * l x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [D.action, End.mem_eigenspace_iff.mp hy, map_smul, ← D.smul, map_smul, smul_eq_mul]

theorem image_isCompl (H : QuadraticOperator f a b) :
    IsCompl (D.imageSpace a) (D.imageSpace b) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx hy =>
      (Module.forall_dual_apply_eq_zero_iff k x).mp fun l => ?_
    apply (mul_eq_zero.mp (show ρ (a - b) * l x = 0 from ?_)).resolve_left
      (H.unit.map ρ).ne_zero
    rw [map_sub, sub_mul, ← D.image_eval l hx, ← D.image_eval l hy, sub_self]
  · apply codisjoint_iff.mpr
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, rfl⟩ := D.onto v
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (H.isCompl.sup_eq_top.ge
      (Submodule.mem_top (R := R) (x := x)))
    exact Submodule.mem_sup.mpr ⟨q y, ⟨y, hy, rfl⟩, q z, ⟨z, hz, rfl⟩, (map_add _ _ _).symm⟩

variable [FiniteDimensional k V]

private theorem image_finrank_le (H : QuadraticOperator f a b) :
    finrank k (D.imageSpace a) ≤ T.charpoly.rootMultiplicity (ρ a) := by
  have hc := D.image_isCompl H
  have he : (D.imageSpace b).dualAnnihilator ≤ T.eigenspace (ρ a) := by
    intro l hl
    rw [End.mem_eigenspace_iff]
    ext x
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top.ge
      (Submodule.mem_top (R := k) (x := x)))
    have hz' := (Submodule.mem_dualAnnihilator l).mp hl z hz
    rw [LinearMap.smul_apply, smul_eq_mul, map_add, D.image_eval l hy,
      D.image_eval l hz, map_add, hz', mul_zero, add_zero, add_zero]
  have h1 := Submodule.finrank_add_eq_of_isCompl hc
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (D.imageSpace b)
  have h3 := Submodule.finrank_mono he
  exact le_trans (by omega) (LinearMap.finrank_eigenspace_le T (ρ a))

theorem image_finrank (H : QuadraticOperator f a b) {m n : ℕ}
    (hc : T.charpoly = (X - C (ρ a)) ^ m * (X - C (ρ b)) ^ n) :
    finrank k (D.imageSpace a) = m := by
  have hn : ρ a ≠ ρ b := sub_ne_zero.mp (by rw [← map_sub]; exact (H.unit.map ρ).ne_zero)
  have h1 := D.image_finrank_le H
  have h2 := D.image_finrank_le H.symm
  rw [hc, mul_comm, rootMultiplicity_mul_X_sub_C_pow ((monic_X_sub_C _).pow _).ne_zero,
    rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_ne_zero.mpr hn]), zero_add] at h1
  rw [hc, rootMultiplicity_mul_X_sub_C_pow ((monic_X_sub_C _).pow _).ne_zero,
    rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_ne_zero.mpr hn.symm]), zero_add] at h2
  have hd := congrArg natDegree hc
  rw [LinearMap.charpoly_natDegree, Subspace.dual_finrank_eq, natDegree_mul
    ((monic_X_sub_C _).pow _).ne_zero ((monic_X_sub_C _).pow _).ne_zero,
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one] at hd
  have hs := Submodule.finrank_add_eq_of_isCompl (D.image_isCompl H)
  omega

end DualReduction
end Langlands.Shimura.PEL.KottwitzPointCount
