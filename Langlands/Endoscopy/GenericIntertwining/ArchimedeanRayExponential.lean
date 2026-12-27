import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInverseTwist

/-! # The exponential image of an oriented restricted root ray -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup Module
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

namespace Langlands.RealReductive

/-- Exponential image of the Lie algebra elements in an ambient subspace. -/
def RealReductiveGroup.expSet (R : RealReductiveGroup 𝔸 G) (V : Submodule ℝ 𝔸) : Set G :=
  {g | ∃ X : R.lieAlgebra, (X : 𝔸) ∈ V ∧ R.exp X = g}

theorem RealReductiveGroup.expSet_ad (g : G) (V : Submodule ℝ 𝔸)
    (hv : V ≤ R.lieAlgebra.toSubmodule) :
    R.expSet (V.map (R.ad g)) = MulAut.conj g '' R.expSet V := by
  ext y
  constructor
  · rintro ⟨Y, ⟨X,hX,h⟩, rfl⟩
    let A : R.lieAlgebra := ⟨X,hv hX⟩
    have he : R.adjoint g A = Y := by
      apply Subtype.ext
      rw [R.coe_adjoint_apply, ← R.ad_apply]
      exact h
    exact ⟨R.exp A, ⟨A,hX,rfl⟩, (R.exp_adjoint_eq g A).symm.trans (congrArg R.exp he)⟩
  · rintro ⟨_,⟨X,hX,rfl⟩,rfl⟩
    refine ⟨R.adjoint g X, ⟨_,hX,?_⟩, R.exp_adjoint_eq g X⟩
    rw [R.coe_adjoint_apply, R.ad_apply]

namespace ParabolicPair

/-- The sum includes every positive multiple in the restricted root system. -/
def raySpace (S : ParabolicPair R) (α : Dual ℝ S.splitPart) : Submodule ℝ 𝔸 :=
  ⨆ β ∈ S.rayRoots α, S.rootSpace β

theorem raySpace_le_lie (S : ParabolicPair R) (α : Dual ℝ S.splitPart) :
    S.raySpace α ≤ R.lieAlgebra.toSubmodule :=
  iSup₂_le fun _ _ _ h => (S.mem_rootSpace.mp h).1

def rayExp (S : ParabolicPair R) (α : Dual ℝ S.splitPart) : Set G := R.expSet (S.raySpace α)

theorem mapDirection_neg (e : S.splitPart ≃ₗ[ℝ] P.splitPart) (α : Dual ℝ S.splitPart) :
    S.mapDirection P e (-α) = -(S.mapDirection P e α) := by
  simp [mapDirection, rootRay]

theorem raySpace_map (e : S.splitPart ≃ₗ[ℝ] P.splitPart) (f : 𝔸 →ₗ[ℝ] 𝔸)
    (hr : ∀ β, P.IsRoot (e.symm.dualMap β) ↔ S.IsRoot β)
    (hf : ∀ β, (S.rootSpace β).map f = P.rootSpace (e.symm.dualMap β))
    {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    (S.raySpace α).map f = P.raySpace (S.mapDirection P e α) := by
  simp only [raySpace, Submodule.map_iSup, hf]
  apply le_antisymm
  · refine iSup₂_le fun β hb => le_biSup _ ?_
    obtain ⟨h,rfl⟩ := S.mem_rayRoots.mp hb
    exact P.mem_rayRoots.mpr ⟨(hr β).mpr h, (mapDirection_rootRay e h).symm⟩
  · refine iSup₂_le fun γ hg => ?_
    obtain ⟨h,he⟩ := P.mem_rayRoots.mp hg
    have heq : e.symm.dualMap (e.dualMap γ) = γ := by
      ext X
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
    have hm : e.dualMap γ ∈ S.rayRoots α := by
      refine S.mem_rayRoots.mpr ⟨(hr _).mp (heq.symm ▸ h),?_⟩
      obtain ⟨β,hβ,rfl⟩ := ha
      have hx := congrArg (P.mapDirection S e.symm) he
      rw [mapDirection_rootRay _ h, mapDirection_inverse e hβ ((hr _).mpr hβ)] at hx
      exact hx
    exact heq ▸ (le_biSup (fun β => P.rootSpace (e.symm.dualMap β)) hm)

namespace InverseTwist

variable {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸} {θ : S.splitPart ≃ₗ[ℝ] P.splitPart}
  (h : InverseTwist τ s θ)

include h

private theorem exp (X : R.lieAlgebra) :
    τ (R.exp X) = R.exp (-⟨s X, h.lie X.property⟩) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  apply R.toUnits_injective
  rw [h.units, R.exp_neg, map_inv]
  congr 1
  apply Units.ext
  rw [s.units_val, R.coe_toUnits_exp, involution_apply_exp, R.coe_toUnits_exp]

theorem rayExp_image {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    τ '' S.rayExp α = P.rayExp (S.mapDirection P θ α) := by
  rw [rayExp, rayExp, ← raySpace_map θ s.linear h.root_iff h.rootSpace_map ha]
  ext g
  constructor
  · rintro ⟨_,⟨X,hX,rfl⟩,rfl⟩
    refine ⟨_, ?_, (h.exp X).symm⟩
    exact Submodule.neg_mem _ (show s (X : 𝔸) ∈ (S.raySpace α).map s.linear from ⟨_,hX,rfl⟩)
  · rintro ⟨Y,⟨X,hX,he⟩,rfl⟩
    let Z : R.lieAlgebra := ⟨X,S.raySpace_le_lie α hX⟩
    refine ⟨R.exp (-Z), ⟨-Z,(S.raySpace α).neg_mem hX,rfl⟩,?_⟩
    rw [h.exp]
    apply congrArg R.exp
    apply Subtype.ext
    change -(s.linear (-X)) = (Y : 𝔸)
    rw [map_neg, neg_neg, he]

end InverseTwist
end ParabolicPair
end Langlands.RealReductive

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open private rootSpace_transport from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives

variable (a : WeylLift S P) (b : WeylLift S Q)

theorem rayExp_image {α : Dual ℝ P.splitPart} (ha : α ∈ P.rootDirections.roots) :
    MulAut.conj a.rep⁻¹ '' P.rayExp α = S.rayExp (P.mapDirection S a.split α) := by
  have hr (β : Dual ℝ P.splitPart) : S.IsRoot (a.split.symm.dualMap β) ↔ P.IsRoot β := by
    refine ⟨fun h => ?_, a.isRoot_split⟩
    have he : a.split.dualMap (a.split.symm.dualMap β) = β := by
      ext X
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    exact he ▸ (show P.IsRoot (a.split.dualMap (a.split.symm.dualMap β)) from
      a.inverseLift.isRoot_split h)
  rw [ParabolicPair.rayExp, ParabolicPair.rayExp, ← R.expSet_ad _ _ (P.raySpace_le_lie _),
    ParabolicPair.raySpace_map a.split _ hr (rootSpace_transport a) ha]

/-- The source inversion space on a single crossing, expressed on the common split torus. -/
theorem raySpace_cross {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α) :
    (b.ratio a).reverseSpace.map (R.ad a.rep⁻¹) = S.raySpace α := by
  have hn : α ∉ b.positiveDirections := by
    have hb : -α ∈ b.positiveDirections := by rw [he]; exact Set.mem_insert _ _
    exact (b.directions_chamber.neg_mem (a.directions_chamber.subset ha)).mp hb
  rw [reverseSpace_eq_biSup, ratio_inverse]
  simp only [Submodule.map_iSup, rootSpace_transport, ParabolicPair.raySpace]
  apply le_antisymm
  · refine iSup₂_le fun β hi => le_biSup _ ?_
    have hr := a.isRoot_split hi.1.1
    have hp : S.rootRay (a.split.symm.dualMap β) ∈ a.positiveDirections := by
      rw [a.mem_positiveDirections hr, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
      exact hi.1.2
    have hm : S.rootRay (a.split.symm.dualMap β) ∉ b.positiveDirections :=
      fun h => hi.2.not_gt ((b.mem_positiveDirections hr).mp h)
    rw [he] at hm
    exact S.mem_rayRoots.mpr ⟨hr, Classical.byContradiction fun hh => hm (Or.inr ⟨hp,hh⟩)⟩
  · refine iSup₂_le fun γ hγ => ?_
    obtain ⟨hr,rfl⟩ := S.mem_rayRoots.mp hγ
    have hp : P.IsRoot (a.split.dualMap γ) := a.inverseLift.isRoot_split hr
    have hi : a.split.dualMap γ ∈ (a.ratio b).inversions := by
      refine ⟨⟨hp,(a.mem_positiveDirections hr).mp ha⟩,?_⟩
      change γ (a.split (a.split.symm (b.split Q.regularElement))) < 0
      rw [LinearEquiv.apply_symm_apply]
      exact (Q.isRoot_apply_regularElement_ne_zero (b.inverseLift.isRoot_split hr)).lt_or_gt.resolve_right
        (fun h => hn ((b.mem_positiveDirections hr).mpr h))
    have hx : a.split.symm.dualMap (a.split.dualMap γ) = γ := by
      ext Y
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
    exact hx ▸ (le_biSup (fun β => S.rootSpace (a.split.symm.dualMap β)) hi)

theorem rayExp_cross {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α) :
    MulAut.conj a.rep⁻¹ '' R.expSet (b.ratio a).reverseSpace = S.rayExp α := by
  have hv : (b.ratio a).reverseSpace ≤ R.lieAlgebra.toSubmodule :=
    (show (b.ratio a).reverseSpace ≤ P.nilradical from inf_le_left).trans
      (iSup₂_le fun _ _ _ h => (P.mem_rootSpace.mp h).1)
  rw [ParabolicPair.rayExp, ← a.raySpace_cross b ha he, R.expSet_ad _ _ hv]

theorem rayExp_cross_neg {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α) :
    MulAut.conj b.rep⁻¹ '' R.expSet (a.ratio b).reverseSpace = S.rayExp (-α) := by
  have hn : -α ∉ a.positiveDirections :=
    fun h => (a.directions_chamber.neg_mem (a.directions_chamber.subset ha)).mp h ha
  apply b.rayExp_cross a (α := -α)
  · rw [he]
    exact Set.mem_insert _ _
  · rw [he]
    ext x
    simp only [RootArrangement.cross, neg_neg, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    grind

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
