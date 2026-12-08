import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Algebra.WeylCompleteReducibility
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Killing

/-! # Split adjoint kernels in reductive Lie algebras -/

noncomputable section

open LieAlgebra LieSubalgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Algebra

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The kernel of the adjoint endomorphism is abelian and complements its range. -/
def HasSplitAbelianAdjointKernel (x : L) : Prop :=
  IsCompl (LinearMap.range (ad k L x)) (LinearMap.ker (ad k L x)) ∧
    ∀ y z : L, ad k L x y = 0 → ad k L x z = 0 → ⁅y, z⁆ = 0

/-- A finite-dimensional Lie algebra with central radical has an element whose
adjoint kernel is abelian and complementary to its adjoint range. -/
theorem exists_hasSplitAbelianAdjointKernel [HasCentralRadical k L] :
    ∃ x : L, HasSplitAbelianAdjointKernel (k := k) x := by
  let Z := center k L
  have hZ (z : L) (hz : z ∈ Z) : (LieModule.toEnd k L L z).IsSemisimple := by
    have h : LieModule.toEnd k L L z = 0 := by
      ext y
      change ⁅z, y⁆ = 0
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L z).mp hz y, neg_zero]
    rw [h]
    exact Module.End.isSemisimple_zero
  obtain ⟨S, hSZ⟩ := WeylCompleteReducibility.exists_isCompl (M := L) hZ Z
  have hZS : IsCompl (Z : Submodule k L) (S : Submodule k L) :=
    LieSubmodule.isCompl_toSubmodule.mpr hSZ
  let Q := L ⧸ Z
  let π := LieCentralRadical.quotientHom Z
  have hπ : Function.Surjective π := LieCentralRadical.quotientHom_surjective Z
  have hπker (x : L) : π x = 0 ↔ x ∈ Z := by
    change x ∈ π.ker ↔ x ∈ Z
    rw [LieCentralRadical.quotientHom_ker]
  have hzπ (x : L) (hx : x ∈ S) (hx' : π x = 0) : x = 0 := by
    have h : x ∈ (⊥ : Submodule k L) := hZS.disjoint.le_bot ⟨(hπker x).mp hx', hx⟩
    simpa using h
  have hdecomp (x : L) : ∃ z ∈ Z, ∃ s ∈ S, z + s = x := by
    have h : x ∈ (Z : Submodule k L) ⊔ (S : Submodule k L) := by
      rw [hZS.sup_eq_top]
      exact Submodule.mem_top
    exact Submodule.mem_sup.mp h
  have hlieS (y z : L) : ⁅y, z⁆ ∈ S := by
    obtain ⟨z₀, hz₀, s, hs, rfl⟩ := hdecomp z
    rw [lie_add, (LieModule.mem_maxTrivSubmodule k L L z₀).mp hz₀ y, zero_add]
    exact S.lie_mem hs
  have : HasTrivialRadical k Q := LieCentralRadical.hasTrivialRadical_quotient_center
  obtain ⟨q, hq⟩ := exists_isCartanSubalgebra_engel k Q
  have hmem (y : Q) : y ∈ engel k q ↔ ad k Q q y = 0 := by
    constructor
    · intro hy
      exact congrArg Subtype.val (trivial_lie_zero (engel k q) (engel k q)
        ⟨q, self_mem_engel k q⟩ ⟨y, hy⟩)
    · intro hy
      exact (mem_engel_iff k q y).mpr ⟨1, by simpa using hy⟩
  obtain ⟨x, hx⟩ := hπ q
  have hπlie (y : L) : π (ad k L x y) = ad k Q q (π y) := by
    change π ⁅x, y⁆ = ⁅q, π y⁆
    rw [LieHom.map_lie, hx]
  refine ⟨x, ?_, ?_⟩
  · apply (Submodule.isCompl_iff_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker
      (ad k L x)).ge).mpr
    apply disjoint_iff_inf_le.mpr
    intro v hv
    change v = 0
    obtain ⟨y, rfl⟩ := hv.1
    have hy : ad k L x (ad k L x y) = 0 := hv.2
    have hpow : (ad k Q q ^ 2) (π y) = 0 := by
      rw [pow_two, Module.End.mul_apply, ← hπlie, ← hπlie, hy, map_zero]
    have hker : π y ∈ engel k q := (mem_engel_iff k q _).mpr ⟨2, hpow⟩
    exact hzπ _ (hlieS x y) ((hπlie y).trans ((hmem _).mp hker))
  · intro y z hy hz
    have hyq : π y ∈ engel k q := (hmem _).mpr (by rw [← hπlie, hy, map_zero])
    have hzq : π z ∈ engel k q := (hmem _).mpr (by rw [← hπlie, hz, map_zero])
    have h : ⁅(⟨π y, hyq⟩ : engel k q), (⟨π z, hzq⟩ : engel k q)⁆ = 0 :=
      trivial_lie_zero _ _ _ _
    exact hzπ _ (hlieS y z) (by rw [LieHom.map_lie]; exact congrArg Subtype.val h)

end Langlands.Algebra
