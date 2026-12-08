import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # The rational quotient of a finite central covering -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Set Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.AdelicGroupPoints
open LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

/-- The projection on rational left quotients defined by the covering and rational lift. -/
abbrev rationalQuotientProjection (hσ : IsRationalLift π σ) :
    LeftCosetSpace σ.range → LeftCosetSpace (rationalSubgroup F G) :=
  splitCoverProjection hσ

/-- A covering of the Hausdorff adelic group is Hausdorff. -/
theorem IsFiniteCentralCovering.t2Space (hπ : IsFiniteCentralCovering π) : T2Space E := by
  refine ⟨fun x y hne => ?_⟩
  by_cases hxy : π x = π y
  · exact hπ.isCoveringMap.isSeparatedMap x y hxy hne
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hxy
    exact ⟨π ⁻¹' U, π ⁻¹' V, hU.preimage hπ.isCoveringMap.continuous,
      hV.preimage hπ.isCoveringMap.continuous, hx, hy, hUV.preimage π⟩

omit [IsAffine G.X.left] in
/-- Compact subsets of the adelic group have compact inverse images on the cover. -/
theorem IsFiniteCentralCovering.isProperMap [IsTopologicalGroup E]
    (hπ : IsFiniteCentralCovering π) : IsProperMap π :=
  isProperMap_groupHom_of_finiteKernel hπ.isCoveringMap.continuous hπ.isCoveringMap.isOpenMap
    hπ.surjective hπ.finite_ker

variable [LocallyOfFiniteType G.X.hom]

/-- The lifted principal rational subgroup is discrete. -/
theorem rationalLift_discreteTopology (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) : DiscreteTopology σ.range := by
  let project : σ.range → rationalSubgroup F G :=
    fun x => ⟨π x, by
      obtain ⟨q, hq⟩ := x.property
      rw [← hq, hσ q]
      exact q.property⟩
  have hc : Continuous project :=
    (hπ.isCoveringMap.continuous.comp continuous_subtype_val).subtype_mk _
  apply DiscreteTopology.of_continuous_injective hc
  rintro ⟨_, q, rfl⟩ ⟨_, r, rfl⟩ hqr
  obtain h := congrArg Subtype.val hqr
  change π (σ q) = π (σ r) at h
  rw [hσ q, hσ r] at h
  exact Subtype.ext (congrArg σ (Subtype.ext h))

variable [IsTopologicalGroup E]

/-- The lifted principal rational subgroup is closed. -/
theorem rationalLift_isClosed (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) : IsClosed (σ.range : Set E) := by
  have := hπ.t2Space
  have := rationalLift_discreteTopology hπ hσ
  exact Subgroup.isClosed_of_discreteTopology

omit [LocallyOfFiniteType G.X.hom] in
/-- Compact subsets of the linear rational quotient have compact inverse images
on the covering rational quotient. -/
theorem isProperMap_rationalQuotientProjection (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) : IsProperMap (rationalQuotientProjection hσ) :=
  isProperMap_splitCoverProjection hσ hπ.isCoveringMap.continuous hπ.isCoveringMap.isOpenMap
    hπ.surjective hπ.finite_ker

end Langlands.Covering.CentralCover
