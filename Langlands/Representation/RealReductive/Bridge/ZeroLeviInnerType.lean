import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Representation.RealReductive.LeviGroup

/-! # The zero Levi of a Levi of inner type is of inner type

For a parabolic pair `P` whose Levi `L = P.leviGroup` is of inner type, the group
`M = ⁰M_P = P.zeroLevi` and the group `⁰L = L.zeroReductive` have the same image in `𝔸ˣ`: both
consist of the elements of the Levi on which every continuous real character has square `1`.
Hence they have the same Lie algebra in `𝔸`, and `Ad(m)` on `𝔪_ℂ` corresponds to `Ad(m)` on
`⁰𝔩_ℂ`. Since `⁰L` is of inner type (`zeroReductive_isInnerType`), so is `M`. -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (hL : P.leviGroup.IsInnerType)

/-- An element of `M = ⁰M_P` as an element of the zero group `⁰L` of the Levi `L`. -/
def zeroLeviToLeviZero (g : P.zeroLeviSubgroup) : P.leviGroup.zeroGroup :=
  ⟨⟨g, g.2.1⟩, g.2.2⟩

/-- The Lie algebras of `M` and of `⁰L` coincide in `𝔸`. -/
theorem zeroLevi_lieAlgebra_eq :
    P.zeroLevi.lieAlgebra = (P.leviGroup.zeroReductive hL).lieAlgebra := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  ext X
  rw [RealReductiveGroup.mem_lieAlgebra, RealReductiveGroup.mem_lieAlgebra]
  refine forall_congr' fun t => ⟨fun ⟨g, hg⟩ => ⟨P.zeroLeviToLeviZero g, ?_⟩,
    fun ⟨m, hm⟩ => ⟨⟨m.1.1, m.1.2, m.2⟩, ?_⟩⟩
  · rw [← hg]
    rfl
  · rw [← hm]
    rfl

/-- The complexification `𝔪_ℂ → ⁰𝔩_ℂ` of the identification of the Lie algebras. -/
def complexZeroLeviToLeviZero :
    P.zeroLevi.complexLieAlgebra →ₗ[ℂ] (P.leviGroup.zeroReductive hL).complexLieAlgebra :=
  LinearMap.baseChange ℂ (LieSubalgebra.inclusion (P.zeroLevi_lieAlgebra_eq hL).le).toLinearMap

@[simp] theorem complexZeroLeviInclusion_tmul (a : ℂ) (Y : P.zeroLevi.lieAlgebra) :
    P.complexZeroLeviToLeviZero hL (a ⊗ₜ Y) =
      a ⊗ₜ LieSubalgebra.inclusion (P.zeroLevi_lieAlgebra_eq hL).le Y :=
  rfl

theorem complexZeroLeviInclusion_lie (X Y : P.zeroLevi.complexLieAlgebra) :
    P.complexZeroLeviToLeviZero hL ⁅X, Y⁆ =
      ⁅P.complexZeroLeviToLeviZero hL X, P.complexZeroLeviToLeviZero hL Y⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul a X =>
    induction Y using TensorProduct.inductionOn with
    | tmul b Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, complexZeroLeviInclusion_tmul,
        complexZeroLeviInclusion_tmul, complexZeroLeviInclusion_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, LieHom.map_lie]
    | add Y Z hY hZ => rw [LieRing.lie_add, map_add, hY, hZ, map_add, LieRing.lie_add]
  | add X Z hX hZ => rw [LieRing.add_lie, map_add, hX, hZ, map_add, LieRing.add_lie]

theorem complexZeroLeviToLeviZero_injective :
    Function.Injective (P.complexZeroLeviToLeviZero hL) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
    (LieSubalgebra.inclusion (P.zeroLevi_lieAlgebra_eq hL).le).toLinearMap
    (LieSubalgebra.inclusion_injective _)
  unfold complexZeroLeviToLeviZero
  rw [LinearMap.baseChange_eq_lTensor]
  exact h

theorem exists_complexZeroLeviInclusion_eq (X : (P.leviGroup.zeroReductive hL).complexLieAlgebra) :
    ∃ X₀ : P.zeroLevi.complexLieAlgebra, P.complexZeroLeviToLeviZero hL X₀ = X := by
  induction X using TensorProduct.inductionOn with
  | tmul a Y =>
    exact ⟨a ⊗ₜ LieSubalgebra.inclusion (P.zeroLevi_lieAlgebra_eq hL).ge Y, rfl⟩
  | add X X' hX hX' =>
    obtain ⟨X₀, rfl⟩ := hX
    obtain ⟨X₀', rfl⟩ := hX'
    exact ⟨X₀ + X₀', map_add _ _ _⟩

/-- `Ad(m)` on `⁰𝔩_ℂ` restricts along `𝔪_ℂ → ⁰𝔩_ℂ` to `Ad(m)` on `𝔪_ℂ`. -/
theorem complexAdjoint_complexZeroLeviInclusion (m : P.zeroLeviSubgroup)
    (X : P.zeroLevi.complexLieAlgebra) :
    (P.leviGroup.zeroReductive hL).complexAdjoint (P.zeroLeviToLeviZero m)
        (P.complexZeroLeviToLeviZero hL X) =
      P.complexZeroLeviToLeviZero hL (P.zeroLevi.complexAdjoint m X) := by
  induction X using TensorProduct.inductionOn with
  | tmul a Y =>
    rw [complexZeroLeviInclusion_tmul, RealReductiveGroup.complexAdjoint_tmul,
      RealReductiveGroup.complexAdjoint_tmul, complexZeroLeviInclusion_tmul]
    rfl
  | add X X' hX hX' => rw [map_add, map_add, hX, hX', map_add, map_add]

include hL in
/-- **The zero Levi is of inner type** when the Levi is. -/
theorem zeroLevi_isInnerType : P.zeroLevi.IsInnerType := by
  intro m
  obtain ⟨w, hw, hwi⟩ := exists_innerAutomorphism_intertwines (P.complexZeroLeviToLeviZero hL)
    (P.complexZeroLeviInclusion_lie hL)
    (fun X => (P.exists_complexZeroLeviInclusion_eq hL X).imp fun X₀ hX₀ => by
      rw [hX₀, sub_self]
      exact zero_mem _)
    ((P.leviGroup.zeroReductive_isInnerType hL) (P.zeroLeviToLeviZero m))
  convert hw using 1
  apply Units.ext
  apply LinearMap.ext
  intro X
  apply P.complexZeroLeviToLeviZero_injective hL
  rw [← hwi X]
  exact (P.complexAdjoint_complexZeroLeviInclusion hL m X).symm

end Langlands.RealReductive.ParabolicPair
