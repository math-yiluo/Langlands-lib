import Langlands.Covering.KazhdanPatterson.KPCoverHarishChandraStatement
import Langlands.Representation.Archimedean.CoverEnvelopingAction
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence

/-! # Lifting the Harish-Chandra class across a finite central cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Archimedean Langlands.RealReductive Langlands.LinearLieGroup
open Langlands.Geometry.Manifold
open scoped Manifold ContDiff
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open private modelAdjointConditions modelAdjointConditions_congr modelLieBracket_laws from
  Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof

namespace CoverClass

variable {G : Type} [Group G] {E : Type} [Group E]

private theorem finite_center (p : E →* G) (hk : (p.ker : Set E).Finite)
    (H : Subgroup E) (J : Subgroup G) (heq : H.map p = J) (hf : Finite (Subgroup.center J)) :
    Finite (Subgroup.center H) := by
  classical
  have : Finite p.ker := hk.to_subtype
  let f : H →* J := (p.comp H.subtype).codRestrict J fun x =>
    heq ▸ (show p x ∈ H.map p from ⟨x, x.property, rfl⟩)
  have hsur : Function.Surjective f := by
    intro y
    have hy : y.val ∈ H.map p := heq.ge y.property
    obtain ⟨x, hx, h⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  let c : Subgroup.center H → Subgroup.center J := fun z => ⟨f z.val, by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := hsur y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property x]⟩
  obtain ⟨s, hs⟩ := hsur.hasRightInverse
  let k : Subgroup.center H → p.ker := fun z => ⟨z.val.val * (s (c z).val).val⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    change (f z.val).val * (f (s (c z).val)).val⁻¹ = 1
    rw [hs]
    exact mul_inv_cancel _⟩
  apply Finite.of_injective (fun z => (c z, k z))
  intro x y h
  have he : x.val.val * (s (c x).val).val⁻¹ = y.val.val * (s (c y).val).val⁻¹ :=
    congrArg Subtype.val (congrArg Prod.snd h)
  rw [show c x = c y from congrArg Prod.fst h] at he
  exact Subtype.ext (Subtype.ext (mul_right_cancel he))

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalGroup E]

private theorem derived_eq (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    identityComponentDerivedSubgroup G =
      ⁅Subgroup.connectedComponentOfOne G, Subgroup.connectedComponentOfOne G⁆ := by
  rw [identityComponentDerivedSubgroup, commutator, Subgroup.map_commutator,
    Subgroup.map_top, Subgroup.range_subtype]

private theorem map_derived [LocallyConnectedSpace E] (p : E →* G) (hp : IsFiniteCentralCover p) :
    (identityComponentDerivedSubgroup E).map p = identityComponentDerivedSubgroup G := by
  have h : (Subgroup.connectedComponentOfOne E).map p = Subgroup.connectedComponentOfOne G := by
    have h₁ := hp.isLocalHomeomorph.continuous.image_connectedComponent_subset 1
    rw [map_one] at h₁
    let U : OpenSubgroup G := ⟨(Subgroup.connectedComponentOfOne E).map p,
      hp.isLocalHomeomorph.isOpenMap _ isOpen_connectedComponent⟩
    exact le_antisymm h₁ (U.isClopen.connectedComponent_subset U.one_mem)
  rw [derived_eq, derived_eq, Subgroup.map_commutator, h]

end CoverClass

/-- Lifting the exponential atlas preserves all four Harish-Chandra conditions. -/
theorem kpCoverHarishChandra : KPCoverHarishChandraStatement := by
  intro A _ _ _ _ _ G _ _ _ R hR E _ _ _ p hp
  let := R.expChartedSpace
  have := R.lieGroup ∞
  let := R.coverChartedSpace p hp
  have := R.lieGroup_cover p hp ∞
  have := R.lieGroup (minSmoothness ℝ 3)
  have := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  let I := 𝓘(ℝ, R.lieAlgebra)
  have h := R.isHarishChandraClass hR
  have h₁ : modelAdjointConditions (modelLieBracket I G) (modelLieBracket_laws I)
      (fun g : E => groupTangentConjugation I (p g)) := ⟨h.1, fun g => h.2.2.1 (p g)⟩
  have hbr : modelLieBracket I G = modelLieBracket I E := by
    funext X Y
    exact (R.expChartLieEquiv.map_lie X Y).symm.trans ((R.coverLieEquiv p hp).map_lie X Y)
  have hadj : (fun g : E => groupTangentConjugation I (p g)) =
      (fun g : E => groupTangentConjugation I g) := by
    funext g
    apply ContinuousLinearMap.ext
    intro X
    exact (R.groupTangentConjugation_eq_adjoint (p g) X).trans
      (R.groupTangentConjugation_cover p hp g X).symm
  have h₂ : modelAdjointConditions (modelLieBracket I E) (modelLieBracket_laws I)
      (fun g : E => groupTangentConjugation I g) :=
    modelAdjointConditions_congr hbr hadj h₁
  obtain ⟨P, hP⟩ := exists_minimalParabolicPair R
  have : LocallyConnectedSpace E := ChartedSpace.locallyConnectedSpace R.lieAlgebra E
  exact ⟨h₂.1, R.finite_connectedComponents_cover p hp P
    (P.isMinimal_iff_isMinimalParabolicPair.mp hP), h₂.2,
    CoverClass.finite_center p hp.finite_ker _ _ (CoverClass.map_derived p hp) h.2.2.2⟩

end Langlands.KazhdanPatterson
