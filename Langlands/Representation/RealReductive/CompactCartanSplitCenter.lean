import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter
import Langlands.Representation.RealReductive.SplitComponentZeroGroup

/-! # The split center of a group with compact Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A compact Cartan subalgebra forces the central split Lie subspace to vanish. -/
theorem lieSplitComponent_eq_bot_of_isCompactCartan {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔱 : R.IsCompactCartan 𝔱) : R.lieSplitComponent = ⊥ := by
  have hcartan : 𝔱.IsCartanSubalgebra := h𝔱.1
  refine eq_bot_iff.mpr fun X hX => ?_
  obtain ⟨hp, hz⟩ := R.mem_lieSplitComponent.mp hX
  have ht : X ∈ 𝔱 := by
    rw [← hcartan.self_normalizing]
    apply (𝔱.mem_normalizer_iff' X).mpr
    intro Y _
    rw [(LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra X).mp hz Y]
    exact 𝔱.zero_mem
  exact Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint X (h𝔱.2 ht) hp

/-- When the central split Lie subspace vanishes, the identity component lies in the norm-one
subgroup. -/
theorem connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
    (hs : R.lieSplitComponent = ⊥) : Subgroup.connectedComponentOfOne G ≤ R.zeroGroup := by
  refine R.connectedComponentOfOne_le_closure_range_exp.trans ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨X, rfl⟩
  apply R.mem_zeroGroup_iff_abs.mpr
  intro χ hχ
  obtain ⟨Z, hZ⟩ := R.exists_characterLog_trace χ hχ
  have hZ₀ : (Z : R.lieAlgebra) = 0 := (Submodule.mem_bot ℝ).mp (hs ▸ Z.property)
  apply (characterLog_eq_zero_iff χ _).mp
  rw [hZ X, hZ₀]
  simp

/-- In a connected group with a compact Cartan subalgebra the norm-one subgroup is the whole
group. -/
theorem zeroGroup_eq_top_of_isCompactCartan [ConnectedSpace G]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱) :
    R.zeroGroup = ⊤ := by
  refine eq_top_iff.mpr fun g _ =>
    R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
      (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱) ?_
  change g ∈ connectedComponent (1 : G)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

end Langlands.RealReductive.RealReductiveGroup
