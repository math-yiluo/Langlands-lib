import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.RegularFixedCartan

/-! # Incidence of regular elements and Cartan subgroups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

theorem mem_cartanSubgroup_fixedSubalgebra (g : R.zeroGroup) :
    g ∈ R.cartanSubgroup (R.fixedSubalgebra (g : G)) :=
  R.mem_cartanSubgroup.mpr fun _ hX => R.mem_fixedSubalgebra.mp hX

/-- The Cartan subalgebra of a Cartan subgroup containing a regular element is its fixed algebra. -/
theorem eq_fixedSubalgebra_of_mem_cartanSubgroup (hR : R.IsConnectedRealPoints)
    {g : R.zeroGroup} (hg : R.IsRegular (g : G)) {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) (hgh : g ∈ R.cartanSubgroup h) :
    h = R.fixedSubalgebra (g : G) := by
  have hle : h ≤ R.fixedSubalgebra (g : G) := fun X hX =>
    R.mem_fixedSubalgebra.mpr (R.mem_cartanSubgroup.mp hgh X hX)
  apply le_antisymm hle
  intro X hX
  rw [← hh.self_normalizing]
  apply (h.mem_normalizer_iff X).mpr
  intro Y hY
  rw [R.lie_eq_zero_of_mem_fixedSubalgebra_of_isRegular hR hg hX (hle hY)]
  exact h.zero_mem

/-- Centralizing a regular element preserves its fixed Cartan subalgebra. -/
theorem centralizer_le_normalizer_cartanSubgroup_fixedSubalgebra
    (hR : R.IsConnectedRealPoints) {g : R.zeroGroup} (hg : R.IsRegular (g : G)) :
    Subgroup.centralizer {g} ≤
      Subgroup.normalizer (R.cartanSubgroup (R.fixedSubalgebra (g : G)) : Set R.zeroGroup) := by
  let h := R.fixedSubalgebra (g : G)
  have hh : R.IsCartanSubalgebra h := R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hg
  have hI := connectedRealPointsInnerType A G R hR
  have hle (w : R.zeroGroup) (hw : w ∈ Subgroup.centralizer {g}) :
      R.conjSubalgebra (w : G) h ≤ h := by
    rintro _ ⟨X, hX, rfl⟩
    have he := congrArg (fun z : R.zeroGroup => (z : G))
      (Subgroup.mem_centralizer_singleton_iff.mp hw)
    change (w : G) * (g : G) = (g : G) * (w : G) at he
    apply R.mem_fixedSubalgebra.mpr
    change R.adjoint (g : G) (R.adjoint (w : G) X) = R.adjoint (w : G) X
    rw [← LinearEquiv.mul_apply, ← map_mul, ← he, map_mul, LinearEquiv.mul_apply,
      R.mem_fixedSubalgebra.mp hX]
  intro w hw
  apply (R.mem_cartanNormalizer_iff hI hh (fun _ hX _ hY => R.commute_of_mem_cartan hh hX hY) w).mpr
  refine le_antisymm (hle w hw) ?_
  intro X hX
  refine ⟨R.adjoint ((w⁻¹ : R.zeroGroup) : G) X,
    hle w⁻¹ ((Subgroup.centralizer {g}).inv_mem hw) ⟨X, hX, rfl⟩, ?_⟩
  change R.adjoint (w : G) (R.adjoint ((w⁻¹ : R.zeroGroup) : G) X) = X
  rw [Subgroup.coe_inv, map_inv]
  exact (R.adjoint (w : G)).apply_symm_apply X

/-- The index of the fixed Cartan subgroup in the regular centralizer is finite. -/
theorem relIndex_cartanSubgroup_fixedSubalgebra_ne_zero (hR : R.IsConnectedRealPoints)
    {g : R.zeroGroup} (hg : R.IsRegular (g : G)) :
    (R.cartanSubgroup (R.fixedSubalgebra (g : G))).relIndex (Subgroup.centralizer {g}) ≠ 0 := by
  let h := R.fixedSubalgebra (g : G)
  let : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_innerType
    (connectedRealPointsInnerType A G R hR)
    (R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hg)
  have hn : (R.cartanSubgroup h).relIndex
      (Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup)) ≠ 0 := by
    change Nat.card (R.cartanWeylGroup h) ≠ 0
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  exact fun hz => hn (Subgroup.relIndex_eq_zero_of_le_right
    (R.centralizer_le_normalizer_cartanSubgroup_fixedSubalgebra hR hg) hz)

end Langlands.RealReductive.RealReductiveGroup
