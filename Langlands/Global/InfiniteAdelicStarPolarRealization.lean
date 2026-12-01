import Langlands.Group.StarPolarRealization
import Langlands.Global.InfiniteCompletionRCLike
import Langlands.Global.InfinitePlaceIwasawaBaseChange
import Langlands.Global.InfiniteAdelicGroupProduct
import Langlands.GroupScheme.AffinePolarCompact
import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof

/-! # Star-closed polar realizations of archimedean point groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Group.StarPolarCyclic

/-- **Realization at one infinite place.** For a connected reductive group `G` over a number
field `F` and an infinite place `v`, the group `G(F_v)` has a topological embedding into complex
matrices whose image is a star-closed polar group. -/
theorem InfinitePlaceGroupPoints.exists_starPolar_realization {F : Type u} [Field F]
    [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (v : NumberField.InfinitePlace F) :
    ∃ (d : ℕ) (φ : InfinitePlaceGroupPoints F G v →* Matrix (Fin d) (Fin d) ℂ),
      Topology.IsEmbedding φ ∧ IsStarPolar (Set.range φ) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let Gv := completionBaseChange F G v
  have hGv : IsConnectedReductive Gv := isConnectedReductive_completionBaseChange F G hG v
  let : IsAffineHom Gv.X.hom := hGv.isAffineHom
  let : IsAffine Gv.X.left := isAffine_of_isAffineHom Gv.X.hom
  let : IsRCLikeNormedField v.Completion := v.completion_isRCLikeNormedField
  let : RCLike v.Completion := IsRCLikeNormedField.rclike v.Completion
  let e := completionBaseChangeHomeomorph F G v
  obtain ⟨d, ρ, hclosed, hstar⟩ :=
    SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement v.Completion Gv hGv
  let S := CommAlgCat.of v.Completion v.Completion
  let : TopologicalSpace (Gv.affinePoints S) := Gv.affinePointsTopologicalSpace S
  let f := (ρ.affineMatrix S).comp e.toMonoidHom
  have hf : Topology.IsClosedEmbedding f :=
    (ρ.isClosedEmbedding_affineMatrix S hclosed).comp e.toHomeomorph.isClosedEmbedding
  have hfe : ∀ y, f (e.symm y) = ρ.affineMatrix S y := fun y =>
    congrArg (ρ.affineMatrix S) (e.apply_symm_apply y)
  refine ⟨d, complexMatrixHom f, isEmbedding_complexMatrixHom f hf,
    isStarPolar_range_complexMatrixHom f hf ?_ ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := hstar _ ⟨e x, rfl⟩
    exact ⟨e.symm y, (hfe y).trans hy⟩
  · intro x
    obtain ⟨a, ha, hpos⟩ :=
      ρ.exists_affineUnitary_right_quotient_posDef (S := v.Completion) hclosed hstar (e x)
    refine ⟨e.symm a, ?_, ?_⟩
    · rw [hfe]
      exact (ρ.mem_affineUnitarySubgroup (S := v.Completion) a).mp ha
    · have hx : f (x * (e.symm a)⁻¹) = ρ.affineMatrix S (e x * a⁻¹) := by
        change ρ.affineMatrix S (e (x * (e.symm a)⁻¹)) = _
        rw [map_mul, map_inv, e.apply_symm_apply]
      rw [hx]
      exact hpos

/-- **Realization of `G(F_∞)`.** For a connected reductive group `G` over a number field `F`, the
group `G(F_∞)` has a topological embedding into complex matrices whose image is a star-closed
polar group: the block-diagonal sum, over the infinite places `v`, of realizations of the factors
`G(F_v)`. -/
theorem InfiniteAdelicGroupPoints.exists_starPolar_realization {F : Type u} [Field F]
    [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (hG : IsConnectedReductive G) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (ρ : InfiniteAdelicGroupPoints F G →* Matrix J J ℂ),
      Topology.IsEmbedding ρ ∧ IsStarPolar (Set.range ρ) := by
  classical
  choose d φ hφ hS using
    fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.exists_starPolar_realization G hG v
  let c := InfiniteAdelicGroupPoints.completions F G
  refine ⟨Σ v, Fin (d v), inferInstance, inferInstance, (blockHom φ).comp c.toMonoidHom,
    (isEmbedding_blockHom φ hφ).comp c.toHomeomorph.isEmbedding, ?_⟩
  have hr : Set.range ((blockHom φ).comp c.toMonoidHom) = Set.range (blockHom φ) := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c.symm x, congrArg (blockHom φ) (c.apply_symm_apply x)⟩
  rw [hr]
  exact isStarPolar_range_blockHom φ hS

end Langlands.Global
