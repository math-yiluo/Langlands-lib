import Langlands.Algebra.ReductiveAdjointCentralizer
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Reductivity of a split fixed Lie subalgebra -/

noncomputable section

open LieAlgebra LieModule LieSubmodule Module

set_option autoImplicit false

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The Lie subalgebra fixed by a Lie algebra automorphism. -/
def lieEquivFixedSubalgebra (e : L ≃ₗ⁅K⁆ L) : LieSubalgebra K L where
  toSubmodule := LinearMap.ker (e.toLinearMap - 1)
  lie_mem' := by
    intro x y hx hy
    change e x - x = 0 at hx
    change e y - y = 0 at hy
    change e ⁅x, y⁆ - ⁅x, y⁆ = 0
    rw [e.map_lie, sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_self]

variable (e : L ≃ₗ⁅K⁆ L)

local notation "Fixed" => lieEquivFixedSubalgebra e
local notation "P" => LinearMap.range (e.toLinearMap - 1)

@[simp]
theorem mem_lieEquivFixedSubalgebra_iff (x : L) : x ∈ Fixed ↔ e x = x :=
  sub_eq_zero

/-- An invariant pairing is zero between a fixed vector and the image of
the automorphism minus the identity. -/
theorem bilinForm_lieEquivFixed_range_zero (B : LinearMap.BilinForm K L)
    (hB : ∀ x y, B (e x) (e y) = B x y) (x : Fixed) {y : L} (hy : y ∈ P) :
    B (x : L) y = 0 := by
  obtain ⟨z, rfl⟩ := hy
  have hx := (mem_lieEquivFixedSubalgebra_iff e (x : L)).mp x.property
  have heq : B (x : L) (e z) = B (x : L) z := by
    rw [← hB (x : L) z, hx]
  change B (x : L) (e z - z) = 0
  rw [map_sub, heq, sub_self]

variable [FiniteDimensional K L]

/-- A nondegenerate pairing preserved by a split automorphism restricts
nondegenerately to its fixed subalgebra. -/
theorem nondegenerate_restrict_lieEquivFixedSubalgebra (B : LinearMap.BilinForm K L)
    (hB : ∀ x y, B (e x) (e y) = B x y) (hnd : B.Nondegenerate)
    (hs : IsCompl P (Fixed).toSubmodule) : (B.restrict (Fixed).toSubmodule).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply Subtype.ext
  apply hnd.1
  intro y
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    Submodule.mem_sup.mp (show y ∈ (Fixed).toSubmodule ⊔ P from
      hs.symm.sup_eq_top.symm ▸ Submodule.mem_top)
  have hxu : B (x : L) u = 0 := hx ⟨u, hu⟩
  rw [map_add, hxu, bilinForm_lieEquivFixed_range_zero e B hB x hv, add_zero]

variable [CharZero K] [IsKilling K (L ⧸ center K L)]

omit [CharZero K] in
private theorem mem_center_of_killingForm_lieEquivFixed_zero (hs : IsCompl P (Fixed).toSubmodule)
    (x : Fixed) (hx : ∀ y : Fixed, killingForm K L (x : L) (y : L) = 0) : (x : L) ∈ center K L := by
  have hzero (y : L) : killingForm K L (x : L) y = 0 := by
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      Submodule.mem_sup.mp (show y ∈ (Fixed).toSubmodule ⊔ P from
        hs.symm.sup_eq_top.symm ▸ Submodule.mem_top)
    rw [map_add, hx ⟨u, hu⟩, zero_add]
    exact bilinForm_lieEquivFixed_range_zero e (killingForm K L) (killingForm_of_equiv_apply e) x hv
  apply (centerQuotientLieHom_eq_zero_iff (x : L)).mp
  apply (LieAlgebra.IsKilling.killingForm_nondegenerate K (L ⧸ center K L)).1
  intro y
  obtain ⟨u, rfl⟩ := centerQuotientLieHom_surjective y
  rw [killingForm_centerQuotient]
  exact hzero u

/-- The fixed algebra of a split automorphism of an algebra with nondegenerate
central-quotient Killing form has central radical. -/
theorem hasCentralRadical_lieEquivFixedSubalgebra (hs : IsCompl P (Fixed).toSubmodule) :
    HasCentralRadical K Fixed := by
  apply hasCentralRadical_of_radical_le
  intro x hx
  apply (LieModule.mem_maxTrivSubmodule K Fixed Fixed x).mpr
  intro y
  apply Subtype.ext
  have hZ : ((⁅y, x⁆ : Fixed) : L) ∈ center K L :=
    mem_center_of_killingForm_lieEquivFixed_zero e hs ⁅y, x⁆ fun z ↦
      traceForm_eq_zero_of_mem_lie_radical (M := L)
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hx) z
  have hD : ((⁅y, x⁆ : Fixed) : L) ∈ derivedSeries K L 1 := by
    change ⁅(y : L), (x : L)⁆ ∈ ((derivedSeries K L 1 : LieIdeal K L) : LieSubalgebra K L).toSubmodule
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨(y : L), (x : L), rfl⟩
  exact (Submodule.disjoint_def.mp
    (isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := L)).disjoint) _ hZ hD

/-- The central quotient of the split fixed subalgebra has nondegenerate Killing form. -/
theorem isKilling_lieEquivFixedSubalgebra_centerQuotient (hs : IsCompl P (Fixed).toSubmodule) :
    IsKilling K (Fixed ⧸ center K Fixed) :=
  isKilling_centerQuotient ((hasCentralRadical_iff K Fixed).mp
    (hasCentralRadical_lieEquivFixedSubalgebra e hs))

end Langlands.Algebra
