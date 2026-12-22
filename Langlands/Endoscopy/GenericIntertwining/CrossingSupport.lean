import Langlands.Endoscopy.GenericIntertwining.CrossingDimension

/-! # Root support of a step on any common split torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open ClassicalTable SignedPermutation Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition RelativeRoot

universe u

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

/-- Each weight positive for the middle parabolic and negative for the last
already occurs in the source radical. The inclusion is intrinsic to the three
cocharacters, with no preferred split torus. -/
def CrossingSupport (χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) : Prop :=
  tangentSubmodule (Dynamic.unipotent ψ ⊓ Dynamic.unipotent (Dynamic.oppositeCocharacter ξ)) ≤
    tangentSubmodule (Dynamic.unipotent χ)

variable [LocallyOfFiniteType G.X.hom] {s t e : cocharacterLattice S} {m : ℕ}
    {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}

/-- Detect the inclusion in any split torus through which the three cocharacters factor. -/
theorem crossingSupport_iff (hi : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G)
    (s t e : cocharacterLattice S) :
    CrossingSupport (CommGroupScheme.groupHom s ≫ i) (CommGroupScheme.groupHom t ≫ i)
        (CommGroupScheme.groupHom e ≫ i) ↔
      ∀ α ∈ relativeRoots i, 0 < latticePairing S α t → latticePairing S α e < 0 →
        0 < latticePairing S α s := by
  unfold CrossingSupport
  rw [← groupHom_neg_comp_eq_oppositeCocharacter]
  constructor
  · intro h α hα ht he
    have h' := inf_le_inf_left (weightSpace i α) h
    rw [weightSpace_inf_tangentSubmodule_unipotent_inf_unipotent hi,
      weightSpace_inf_tangentSubmodule_unipotent hi, map_neg, ite_eq_left ⟨ht, neg_pos.mpr he⟩] at h'
    by_contra hn
    rw [ite_eq_right hn] at h'
    exact (mem_relativeRoots.mp hα).2 (bot_unique h')
  · intro h
    let A := {α | 0 < latticePairing S α t}
    let B := {α | 0 < latticePairing S α (-e)}
    have hind := (isInternal_weightSpace_of_isSplitTorus k G S hi i).submodule_iSupIndep
    have hd : Disjoint (A \ B) B := Set.disjoint_left.mpr fun _ hu hv => hu.2 hv
    have hle : (⨆ α ∈ A ∩ B, weightSpace i α) ≤ ⨆ α ∈ B, weightSpace i α :=
      iSup₂_le fun α hα => le_iSup₂_of_le α hα.2 le_rfl
    rw [tangentSubmodule_inf, tangentSubmodule_unipotent_eq_weightRegion hi,
      tangentSubmodule_unipotent_eq_weightRegion hi, tangentSubmodule_unipotent_eq_weightRegion hi]
    change (⨆ α ∈ A, weightSpace i α) ⊓ (⨆ α ∈ B, weightSpace i α) ≤ _
    conv_lhs =>
      lhs
      rw [show A = (A ∩ B) ∪ (A \ B) by ext x; simp, iSup_union]
    rw [sup_inf_assoc_of_le _ hle, (hind.disjoint_biSup_biSup hd).eq_bot, sup_bot_eq]
    refine iSup₂_le fun α hα => ?_
    by_cases hz : weightSpace i α = ⊥
    · exact hz.le.trans bot_le
    have ht : 0 < latticePairing S α t := hα.1
    have he : 0 < latticePairing S α (-e) := hα.2
    rw [map_neg, neg_pos] at he
    have hα0 : α ≠ 0 := by rintro rfl; simp at ht
    exact le_iSup₂_of_le α (h α (mem_relativeRoots.mpr ⟨hα0, hz⟩) ht he) le_rfl

/-- The signs of a maximal move imply the inclusion independently of the dimensions
of the root spaces. -/
theorem BlockPairings.crossingSupport (H : BlockPairings i s t e d₀ d₁ d₂ v σ)
    (hi : IsSplitTorus S.toGrp) (move : MaximalMove v σ r) :
    CrossingSupport (CommGroupScheme.groupHom s ≫ i) (CommGroupScheme.groupHom t ≫ i)
      (CommGroupScheme.groupHom e ≫ i) := by
  apply (crossingSupport_iff hi i s t e).mpr
  intro α hα ht he
  have hz := (H α hα).zeros
  have hn := (H α hα).neg.between move
  omega

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
