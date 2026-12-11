import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanRootDecomposition
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Mathlib.RingTheory.Flat.Basic

/-! # The zero root space of a Cartan subalgebra -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Function
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

private theorem cartanRootSpace_zero_eq_range (h𝔥 : R.IsCartanSubalgebra 𝔥) :
    R.cartanRootSpace 𝔥 0 = LinearMap.range (𝔥.toSubmodule.subtype.baseChange ℂ) := by
  apply le_antisymm
  · intro X hX
    obtain ⟨U, V, hUV⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace h𝔥 hX
    exact ⟨(1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V, by simpa using hUV.symm⟩
  · rintro X ⟨Z, rfl⟩
    induction Z using TensorProduct.inductionOn with
    | tmul z Y =>
      have hbr (W : 𝔥) : ⁅(W : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0 :=
        Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan h𝔥 W.2 Y.2).eq)
      simp [R.mem_cartanRootSpace 𝔥, LinearMap.baseChange_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, hbr]
    | add Z W hZ hW => simpa only [map_add] using Submodule.add_mem _ hZ hW

/-- The zero root space is the complexified Cartan and has its real dimension. -/
theorem finrank_cartanRootSpace_zero (h𝔥 : R.IsCartanSubalgebra 𝔥) :
    Module.finrank ℂ (R.cartanRootSpace 𝔥 0) = Module.finrank ℝ 𝔥 := by
  have hi : Injective (𝔥.toSubmodule.subtype.baseChange ℂ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  rw [cartanRootSpace_zero_eq_range h𝔥, LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange]
  rfl

/-- A Cartan element acts trivially on the zero root space. -/
theorem complexAdjoint_eq_self_of_mem_zeroRootSpace (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (h : R.cartanSubgroup 𝔥) {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 0) :
    R.complexAdjoint ((h : R.zeroGroup) : G) X = X := by
  obtain ⟨U, V, rfl⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace h𝔥 hX
  simp [R.mem_cartanSubgroup.mp h.2 _ U.2, R.mem_cartanSubgroup.mp h.2 _ V.2]

end Langlands.RealReductive.RealReductiveGroup
