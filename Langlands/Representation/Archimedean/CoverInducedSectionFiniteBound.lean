import Langlands.Representation.Archimedean.CoverInducedSectionTopology
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Finite derivative bounds for continuous maps on normalized sections -/

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive _root_.Topology
open scoped _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G) (P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W)) [CompactSpace ↥(R.coverMaximalCompact p)]

/-- The tuple of all compact right derivative words of a normalized section. -/
def coverInducedSectionWordMap (ν : P.ComplexDual) :
    P.inducedSmooth p τ ν →ₗ[ℂ] (List ↥R.lieAlgebra → C(R.coverMaximalCompact p, W)) :=
  LinearMap.pi (coverInducedSectionRightWord p P τ ν)

/-- The topology of normalized sections is induced by their compact derivative tuple. -/
theorem isInducing_coverInducedSectionWordMap (ν : P.ComplexDual) :
    let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
    IsInducing (coverInducedSectionWordMap p P τ ν) := by
  intro
  let e := coverInducedSectionWordMap p P τ ν
  refine ⟨le_antisymm ?_ ?_⟩
  · apply continuous_iff_le_induced.mp
    exact continuous_pi (continuous_coverInducedSectionRightWord p P τ ν)
  · apply continuous_id_iff_le.mp
    let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := TopologicalSpace.induced e inferInstance
    have he : Continuous e := continuous_induced_dom
    exact (continuous_coverInducedSectionTopology_iff p P τ (f := id)).mpr
      fun w => (continuous_apply w).comp he

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Every continuous linear map from normalized sections to a normed space is bounded
by the supremum of finitely many compact derivative seminorms. -/
theorem exists_coverInducedSectionFiniteBound {ν : P.ComplexDual}
    (J : P.inducedSmooth p τ ν →ₗ[ℂ] V)
    (hJ : Continuous[coverInducedSectionTopology p P τ ν, inferInstance] J) :
    ∃ (I : Finset (List ↥R.lieAlgebra)) (C : ℝ), 0 < C ∧
      ∀ F, ‖J F‖ ≤ C * ‖fun i : I => coverInducedSectionRightWord p P τ ν i.val F‖ := by
  classical
  let A := ↥(P.inducedSmooth p τ ν)
  let B := C(R.coverMaximalCompact p, W)
  let ι := List ↥R.lieAlgebra
  let : TopologicalSpace A := coverInducedSectionTopology p P τ ν
  let e := coverInducedSectionWordMap p P τ ν
  let s := SeminormFamily.sigma
    (fun w : ι => fun _ : Unit => (normSeminorm ℂ B).comp (LinearMap.proj w))
  have hs : WithSeminorms s :=
    withSeminorms_pi (fun _ : ι => norm_withSeminorms ℂ B)
  obtain ⟨t, C, hC, hbound⟩ := Seminorm.bound_comp_of_isInducing
    (p := (normSeminorm ℂ V).comp J) hJ.norm hs (isInducing_coverInducedSectionWordMap p P τ ν)
  let I : Finset ι := t.image Sigma.fst
  refine ⟨I, C, by exact_mod_cast pos_of_ne_zero hC, fun F => (hbound F).trans ?_⟩
  change (C : ℝ) * ((t.sup s) (e F)) ≤
    (C : ℝ) * ‖fun i : I => coverInducedSectionRightWord p P τ ν i.val F‖
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  apply Seminorm.finset_sup_apply_le (norm_nonneg _)
  intro j hj
  have hjI : j.1 ∈ I := Finset.mem_image.mpr ⟨j, hj, rfl⟩
  exact norm_le_pi_norm (fun i : I => coverInducedSectionRightWord p P τ ν i.val F) ⟨j.1, hjI⟩

end Langlands.Archimedean
