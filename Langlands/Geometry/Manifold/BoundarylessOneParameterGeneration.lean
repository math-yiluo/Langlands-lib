import Langlands.Geometry.Manifold.BoundarylessConjugationSlice
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Generation near the identity by one-parameter subgroups -/

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Every point of some neighborhood of the identity is a product of chosen
one-parameter subgroups along a basis of the tangent Lie algebra. -/
def HasOneParameterProductNeighborhood : Prop :=
  range (subspaceParameterProduct I (G := G) (⊤ : Submodule ℝ E)) ∈ 𝓝 (1 : G)

theorem hasOneParameterProductNeighborhood :
    HasOneParameterProductNeighborhood (G := G) I := by
  let F := (⊤ : Submodule ℝ E)
  let f := subspaceParameterProduct I (G := G) F
  let A : F ≃L[ℝ] E := (Submodule.topEquiv : F ≃ₗ[ℝ] E).toContinuousLinearEquiv
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hf := contMDiff_subspaceParameterProduct I (G := G) F
  have hd : HasMFDerivAt 𝓘(ℝ, F) I f 0 A.toContinuousLinearMap :=
    hasMFDerivAt_subspaceParameterProduct I F
  let c := (chartAt H (f 0)).trans I.toHomeomorph.toOpenPartialHomeomorph
  let ψ : F → E := c ∘ f
  let U := f ⁻¹' c.source
  have h0 : f 0 ∈ c.source := ⟨mem_chart_source H (f 0), mem_univ _⟩
  have hU : IsOpen U := c.open_source.preimage hf.continuous
  have hψ : ContDiffAt ℝ ∞ ψ 0 := by
    have hs : ContDiffOn ℝ ∞ ψ U :=
      ((contMDiffOn_extChartAt (I := I) (x := f 0)).comp hf.contMDiffOn (fun _ hz ↦ hz.1)).contDiffOn
    exact hs.contDiffAt (hU.mem_nhds h0)
  have hdψ : HasFDerivAt ψ A.toContinuousLinearMap 0 := by
    have hc := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (f 0))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at hc
    have h := (hc.comp 0 hd).hasFDerivAt
    change HasFDerivAt ψ ((ContinuousLinearMap.id ℝ E).comp A.toContinuousLinearMap) 0 at h
    rwa [ContinuousLinearMap.id_comp] at h
  let e := (hψ.toOpenPartialHomeomorph ψ hdψ (by simp)).restrOpen U hU
  let q := e.trans c.symm
  have he : (0 : F) ∈ e.source := ⟨hψ.mem_toOpenPartialHomeomorph_source hdψ (by simp), h0⟩
  have hq : (0 : F) ∈ q.source := ⟨he, c.map_source h0⟩
  have hforward : EqOn f q q.source := fun x hx ↦ (c.left_inv hx.1.2).symm
  have hmem : (1 : G) ∈ q.target := by
    have h := q.map_source hq
    rwa [← hforward hq, show f 0 = 1 from subspaceParameterProduct_zero I F] at h
  exact Filter.mem_of_superset (q.open_target.mem_nhds hmem) fun g hg ↦
    ⟨q.symm g, (hforward (q.map_target hg)).trans (q.right_inv hg)⟩

/-- A subgroup containing all one-parameter subgroups contains the
identity component of the smooth group. -/
theorem connectedComponentOfOne_le_of_contains_oneParameter
    [IsTopologicalGroup G] (S : Subgroup G)
    (hS : ∀ (X : GroupLieAlgebra I G) (t : ℝ),
      boundarylessOneParameterSubgroup X (Multiplicative.ofAdd t) ∈ S) :
    Subgroup.connectedComponentOfOne G ≤ S := by
  have hm : (S : Set G) ∈ 𝓝 (1 : G) := by
    refine Filter.mem_of_superset (hasOneParameterProductNeighborhood (G := G) I) ?_
    rintro g ⟨x, rfl⟩
    let b := Module.finBasis ℝ (⊤ : Submodule ℝ E)
    change ((List.finRange _).map
      (fun i ↦ boundarylessOneParameterSubgroup (b i : E)
        (Multiplicative.ofAdd (b.equivFun x i)))).prod ∈ S
    exact S.list_prod_mem (by
      intro y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact hS _ _)
  have hOpen : IsOpen (S : Set G) := S.isOpen_of_mem_nhds hm
  exact IsClopen.connectedComponent_subset
    ⟨(⟨S, hOpen⟩ : OpenSubgroup G).isClosed, hOpen⟩ S.one_mem

end Langlands.Geometry.Manifold
