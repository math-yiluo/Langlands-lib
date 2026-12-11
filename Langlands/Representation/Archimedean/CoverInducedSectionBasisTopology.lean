import Langlands.Representation.Archimedean.CoverInducedSectionTopology
import Langlands.Representation.Archimedean.CoverParabolicFactorization

/-! # Countable derivative coordinates for normalized sections -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Function Langlands.RealReductive _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R) (hp : IsFiniteCentralCover p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W)) (ν : P.ComplexDual)
  [CompactSpace ↥(R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p

/-- The compact right derivative coordinates whose directions are drawn from
the chosen finite real Lie algebra basis. -/
def coverInducedSectionBasisWordMap :
    P.inducedSmooth p τ ν →ₗ[ℂ] (List (Fin (Module.finrank ℝ ↥R.lieAlgebra)) → C(K, W)) :=
  LinearMap.pi fun v => coverInducedSectionRightWord p P τ ν
    (v.map (Module.finBasis ℝ ↥R.lieAlgebra))

include hp in
/-- The words in the finite real Lie algebra basis induce the topology
defined using all compact right derivative words. -/
theorem isInducing_coverInducedSectionBasisWordMap :
    let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
    IsInducing (coverInducedSectionBasisWordMap p P τ ν) := by
  intro
  let e := coverInducedSectionBasisWordMap p P τ ν
  let ι := Fin (Module.finrank ℝ ↥R.lieAlgebra)
  let b := Module.finBasis ℝ ↥R.lieAlgebra
  refine ⟨le_antisymm ?_ ?_⟩
  · apply continuous_iff_le_induced.mp
    exact continuous_pi fun v => continuous_coverInducedSectionRightWord p P τ ν (v.map b)
  · apply continuous_id_iff_le.mp
    let S := ↥(P.inducedSmooth p τ ν)
    let : TopologicalSpace S := TopologicalSpace.induced e inferInstance
    have he : Continuous e := continuous_induced_dom
    apply (continuous_coverInducedSectionTopology_iff p P τ (f := id)).mpr
    intro w
    suffices h : ∀ v : List ι, Continuous (coverInducedSectionRightWord p P τ ν (v.map b ++ w)) by
      exact h []
    induction w with
    | nil =>
        intro v
        rw [List.append_nil]
        exact (continuous_apply v).comp he
    | cons X w ih =>
        intro v
        have heq (F : S) :
            coverInducedSectionRightWord p P τ ν (v.map b ++ X :: w) F =
              ∑ i : ι, b.equivFun X i •
                coverInducedSectionRightWord p P τ ν ((v ++ [i]).map b ++ w) F := by
          ext k
          have h := sectionRightWord_spec p P τ F
          simpa only [coverInducedSectionRightWord, coverInducedSectionRightWordAlong,
            LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, ContinuousMap.sum_apply,
            ContinuousMap.smul_apply, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append] using
            coverRightWords_append_basis R p hp
              (fun u => iteratedRightDerivative (R.coverOneParameter p) u F.val)
              h.1 h.2 b (v.map b) X w k.val
        rw [funext heq]
        exact continuous_finsetSum _ fun i _ => (ih (v ++ [i])).const_smul (b.equivFun X i)

include hp in
/-- The countable compact derivative tuple is injective because its zeroth
coordinate is the compact restriction of the normalized section. -/
theorem isEmbedding_coverInducedSectionBasisWordMap :
    let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
    IsEmbedding (coverInducedSectionBasisWordMap p P τ ν) := by
  intro
  refine ⟨isInducing_coverInducedSectionBasisWordMap p P hp τ ν, ?_⟩
  intro F F' h
  apply P.inducedCompactRestriction_injective p hp τ ν
  exact congrArg (fun a : List (Fin (Module.finrank ℝ ↥R.lieAlgebra)) → C(K, W) =>
    (a [] : K → W)) h

/-- Pull back the uniformity of the countable product of compact coordinates. -/
@[instance_reducible]
def coverInducedSectionUniformSpace : UniformSpace ↥(P.inducedSmooth p τ ν) :=
  let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
  (isEmbedding_coverInducedSectionBasisWordMap p P hp τ ν).comapUniformSpace
    (coverInducedSectionBasisWordMap p P τ ν)

theorem isUniformEmbedding_coverInducedSectionBasisWordMap :
    let : UniformSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionUniformSpace p P hp τ ν
    IsUniformEmbedding (coverInducedSectionBasisWordMap p P τ ν) := by
  intro
  let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
  exact ⟨⟨rfl⟩, (isEmbedding_coverInducedSectionBasisWordMap p P hp τ ν).injective⟩

theorem isUniformAddGroup_coverInducedSection :
    let : UniformSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionUniformSpace p P hp τ ν
    IsUniformAddGroup ↥(P.inducedSmooth p τ ν) := by
  intro
  exact (isUniformEmbedding_coverInducedSectionBasisWordMap p P hp τ ν).isUniformInducing
    |>.isUniformAddGroup (coverInducedSectionBasisWordMap p P τ ν)

include hp in
theorem firstCountableTopology_coverInducedSection :
    let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
    FirstCountableTopology ↥(P.inducedSmooth p τ ν) := by
  intro
  exact (isInducing_coverInducedSectionBasisWordMap p P hp τ ν).firstCountableTopology

end Langlands.Archimedean
