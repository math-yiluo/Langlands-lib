import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRelativeDensity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayTransport

/-! # Restricting fine directions at an adjacent crossing -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R} (a : WeylLift S P) (b : WeylLift S Q)
  (A : ParabolicPair P.zeroLevi) {δ : Dual ℝ S.splitPart}

/-- Restrict to the outer split part, identify it with the reference split
part, and normalize there. A purely inner direction projects to zero. -/
def projectDirection (γ : Dual ℝ (P.refinement A).splitPart) : Dual ℝ S.splitPart :=
  S.rootRay (a.split.symm.dualMap (P.refinementOuterRoot A γ))

theorem projectDirection_ray {β : Dual ℝ (P.refinement A).splitPart}
    (hb : (P.refinement A).IsRoot β) :
    a.projectDirection A ((P.refinement A).rootRay β) = a.projectDirection A β := by
  have he : P.refinementOuterRoot A ((P.refinement A).rootRay β) =
      |β (P.refinement A).regularElement|⁻¹ • P.refinementOuterRoot A β := rfl
  rw [projectDirection, he, map_smul, S.rootRay_pos_smul ((P.refinement A).rootRay_factor_pos hb)]
  rfl

private theorem projectDirection_of_inversion
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections δ)
    {β : Dual ℝ (P.refinement A).splitPart}
    (hβ : P.refinementOuterRoot A β ∈ (a.ratio b).inversions) :
    a.projectDirection A β = δ := by
  let γ := a.split.symm.dualMap (P.refinementOuterRoot A β)
  have hr : S.IsRoot γ := a.isRoot_split hβ.1.1
  have ha : S.rootRay γ ∈ a.positiveDirections := by
    apply (a.mem_positiveDirections hr).mpr
    rw [show γ = _ from rfl, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    exact hβ.1.2
  have hn : S.rootRay γ ∉ b.positiveDirections :=
    fun h => hβ.2.not_gt ((b.mem_positiveDirections hr).mp h)
  rw [he] at hn
  by_contra hne
  exact hn (Or.inr ⟨ha, hne⟩)

private theorem inversion_of_projectDirection
    (hδ : δ ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections δ)
    {β : Dual ℝ (P.refinement A).splitPart} (hb : (P.refinement A).IsRoot β)
    (hp : a.projectDirection A β = δ) :
    β ∈ (P.refinement A).positiveRoots ∧ P.refinementOuterRoot A β ∈ (a.ratio b).inversions := by
  let γ := a.split.symm.dualMap (P.refinementOuterRoot A β)
  have hpos : 0 < γ (a.split P.regularElement) := by
    have ht : 0 < a.projectDirection A β (a.split P.regularElement) := by
      rw [hp]
      exact hδ.2
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (abs_nonneg _))
  have ho : 0 < P.refinementOuterRoot A β P.regularElement := by
    simpa only [γ, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply] using hpos
  have hβ : β ∈ (P.refinement A).positiveRoots :=
    ⟨hb, (P.pos_regularElement_refinement_iff A hb.2).mpr (Or.inl ho)⟩
  have houter := (P.positiveRoot_refinement_cases A hβ).resolve_right (fun h => by
    rw [h.1, LinearMap.zero_apply] at ho
    exact lt_irrefl _ ho)
  refine ⟨hβ, houter, ?_⟩
  have hn : -δ ∈ b.positiveDirections := he.symm ▸ Or.inl rfl
  have hr : S.IsRoot γ := a.isRoot_split houter.1
  change S.rootRay γ = δ at hp
  rw [← hp, ← show S.rootRay (-γ) = -S.rootRay γ by simp [ParabolicPair.rootRay]] at hn
  exact neg_pos.mp ((b.mem_positiveDirections (S.isRoot_neg hr)).mp hn)

/-- A refined direction occurs in the inversion integral precisely when it
is a root direction projecting onto the crossed ray. -/
theorem mem_refinedDirections_cross (hδ : δ ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections δ)
    {γ : Dual ℝ (P.refinement A).splitPart} :
    γ ∈ (a.ratio b).refinedDirections A ↔
      γ ∈ (P.refinement A).rootDirections.roots ∧ a.projectDirection A γ = δ := by
  rw [mem_refinedDirections]
  constructor
  · rintro ⟨β, ⟨hβ, ho⟩, rfl⟩
    exact ⟨⟨β, hβ.1, rfl⟩, (a.projectDirection_ray A hβ.1).trans
      (a.projectDirection_of_inversion b A he ho)⟩
  · rintro ⟨⟨β, hb, rfl⟩, hp⟩
    rw [a.projectDirection_ray A hb] at hp
    exact ⟨β, a.inversion_of_projectDirection b A hδ he hb hp, rfl⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
