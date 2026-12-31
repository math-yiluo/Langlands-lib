import Langlands.Representation.RealReductive.VoganHighestEvaluation
import Langlands.Representation.RealReductive.VoganInducingMultiplicity
import Langlands.Representation.RealReductive.CartanTraceDifferential
import Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionProof
import Langlands.Representation.Archimedean.HarishChandraPairOneParameter

/-! # Separation on the compact Lie algebra by evaluation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair Langlands.LinearLieGroup
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

section
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Every element of the maximal compact of a connected group lies on a
one-parameter subgroup with a tangent in the compact pair. -/
theorem RealReductiveGroup.compactPair_oneParameter (R : RealReductiveGroup A G)
    [ConnectedSpace G] : R.compactPair.HasTangentOneParameterSubgroups := by
  intro k
  have : ConnectedSpace R.maximalCompact := R.connectedSpace_maximalCompact
  have hc : IsConnected (R.compactToUnits.range : Set Aˣ) := by
    rw [MonoidHom.coe_range]
    exact isConnected_range R.isClosedEmbedding_compactToUnits.continuous
  obtain ⟨Z, hZ, he⟩ := subset_expUnit_image_of_isCompact
    R.isInvariantPositiveForm_compactToUnits_range le_rfl R.isCompact_compactToUnits_range
    hc (show R.compactToUnits k ∈ R.compactToUnits.range from ⟨k, rfl⟩)
  change Z ∈ R.compactLieAlgebra at hZ
  rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hZ
  obtain ⟨X, hX, rfl⟩ := hZ
  have ht := R.isPairTangent_maximalCompactOneParameter hX
  refine ⟨R.maximalCompactOneParameter hX,
    ⟨_, R.harishChandraPair_isCompatible.tangent_mem_kAlgebra _ _ ht⟩, ht, ht.1,
    fun s t => Subtype.ext (R.exp_add_smul X s t), Subtype.ext (R.toUnits_injective ?_)⟩
  change R.toUnits (R.exp ((1 : ℝ) • X)) = R.toUnits (k : G)
  rw [one_smul, R.toUnits_exp]
  exact he
end

variable {P : ParabolicPair R} {hp : P.IsMinimal} {χ : P.zeroLeviSubgroup →* ℂˣ}
  {W : ModuleRep.{v,u,w} R.harishChandraPair}

/-- The kernel of evaluation contains no nonzero cyclic compact Lie submodule. -/
theorem ParabolicPair.CharacterEvaluation.separates_cyclic [ConnectedSpace G]
    (e : P.CharacterEvaluation hp χ W) (v : W.Space)
    (hv : cyclicLieSubmodule (W.lieAction.comp R.kAlgebra.incl) v ≤ LinearMap.ker e.ev) :
    v = 0 := by
  have hc : R.compactPair.IsGKModule W.groupAction (W.lieAction.comp R.kAlgebra.incl) :=
    ⟨W.isGKModule.1, W.isGKModule.2.1, fun γ X => W.isGKModule.2.2.1 γ X,
      fun k X => W.isGKModule.2.2.2 k X⟩
  apply e.separates
  intro k
  exact hv (group_stable_of_lie_stable R.compactPair_oneParameter hc
    (cyclicLieSubmodule _ v) (fun X _ => cyclicLieSubmodule_stable _ v X)
    k v (mem_cyclicLieSubmodule _ v))

end Langlands.RealReductive
