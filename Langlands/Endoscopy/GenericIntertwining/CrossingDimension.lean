import Langlands.Endoscopy.GenericIntertwining.InversionDimension
import Langlands.GroupScheme.Dynamic.CommonTorusIntersectionDeterminants
import Langlands.GroupScheme.Reductive.RankOneSignedTangentDimension

/-! # Additivity of the number of scalar integrations -/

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

private theorem region_inf {Idx : Type*} {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Idx → Submodule F V) (hi : iSupIndep W) (A B : Set Idx) :
    (⨆ α ∈ A, W α) ⊓ (⨆ α ∈ B, W α) = ⨆ α ∈ A ∩ B, W α := by
  have h : (⨆ α ∈ A ∩ B, W α) ≤ ⨆ α ∈ B, W α :=
    iSup₂_le fun α hα => le_iSup₂_of_le α hα.2 le_rfl
  have d : Disjoint (A \ B) B := Set.disjoint_left.mpr fun _ hu hv => hu.2 hv
  conv_lhs =>
    lhs
    rw [show A = (A ∩ B) ∪ (A \ B) by ext x; simp, iSup_union]
  rw [sup_inf_assoc_of_le _ h, (hi.disjoint_biSup_biSup d).eq_bot, sup_bot_eq]

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

/-- Dimension in the frame of two cocharacters, before choosing a representative. -/
def betweenDimension (χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) : ℕ :=
  Module.finrank k (tangentSubmodule (Dynamic.unipotent ψ ⊓
    Dynamic.unipotent (Dynamic.oppositeCocharacter χ)))

/-- Simultaneous conjugation does not affect the count. -/
theorem betweenDimension_moved (g : RationalPoint k G.X) :
    betweenDimension (moved χ g) (moved ψ g) = betweenDimension χ ψ := by
  unfold betweenDimension moved
  rw [show Dynamic.oppositeCocharacter (χ ≫ (G.innerIso g).hom) =
      Dynamic.oppositeCocharacter χ ≫ (G.innerIso g).hom from (Category.assoc _ _ _).symm,
    ← finrank_tangentSubmodule_comap_iso (G.innerIso g)
      (Dynamic.unipotent (ψ ≫ (G.innerIso g).hom) ⊓
        Dynamic.unipotent (Dynamic.oppositeCocharacter χ ≫ (G.innerIso g).hom))]
  have hc (A B : SubgroupFunctor G) : (A ⊓ B).comap (G.innerIso g).hom =
      A.comap (G.innerIso g).hom ⊓ B.comap (G.innerIso g).hom := by
    apply SubgroupFunctor.ext
    intro T
    rfl
  rw [hc, ← Dynamic.unipotent_eq_comap_of_iso ψ (G.innerIso g),
    ← Dynamic.unipotent_eq_comap_of_iso (Dynamic.oppositeCocharacter χ) (G.innerIso g)]

/-- Roots contributing to the target radical and opposite source radical. -/
def crossings (i : S.toGrp ⟶ G) (s t : cocharacterLattice S) : Set (characterLattice S) :=
  {α | α ∈ relativeRoots i ∧ latticePairing S α s < 0 ∧ 0 < latticePairing S α t}

variable [LocallyOfFiniteType G.X.hom] {s t e : cocharacterLattice S} {m : ℕ}
    {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}

/-- The crossing count retains the full dimension of each relative weight space. -/
theorem betweenDimension_eq (hi : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G)
    (s t : cocharacterLattice S) :
    betweenDimension (CommGroupScheme.groupHom s ≫ i) (CommGroupScheme.groupHom t ≫ i) =
      Module.finrank k ↥(⨆ α ∈ crossings i s t, weightSpace i α) := by
  let A := {α | 0 < latticePairing S α t}
  let B := {α | 0 < latticePairing S α (-s)}
  have hind := (isInternal_weightSpace_of_isSplitTorus k G S hi i).submodule_iSupIndep
  unfold betweenDimension
  rw [← groupHom_neg_comp_eq_oppositeCocharacter, tangentSubmodule_inf,
    tangentSubmodule_unipotent_eq_weightRegion hi, tangentSubmodule_unipotent_eq_weightRegion hi]
  have h : (⨆ α ∈ A ∩ B, weightSpace i α) = ⨆ α ∈ crossings i s t, weightSpace i α := by
    apply le_antisymm
    · refine iSup₂_le fun α hα => ?_
      have ht : 0 < latticePairing S α t := hα.1
      have hs : 0 < latticePairing S α (-s) := hα.2
      rw [map_neg, neg_pos] at hs
      by_cases h : weightSpace i α = ⊥
      · exact h.le.trans bot_le
      have hα0 : α ≠ 0 := by rintro rfl; simp at ht
      exact le_iSup₂_of_le α ⟨mem_relativeRoots.mpr ⟨hα0,h⟩, hs, ht⟩ le_rfl
    · refine iSup₂_le fun α hα => le_iSup₂_of_le α ⟨hα.2.2, ?_⟩ le_rfl
      change 0 < latticePairing S α (-s)
      rw [map_neg, neg_pos]
      exact hα.2.1
  rw [← h, ← region_inf _ hind]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
theorem BlockPairings.crossings_union (H : BlockPairings i s t e d₀ d₁ d₂ v σ)
    (move : MaximalMove v σ r) : crossings i s e = crossings i s t ∪ crossings i t e := by
  ext α
  simp only [crossings, Set.mem_ofPred_eq, Set.mem_union]
  by_cases hα : α ∈ relativeRoots i
  · have h := H α hα
    have hz := h.zeros
    have hp := h.between move
    have hn := h.neg.between move
    simp only [hα, true_and]
    omega
  · simp [hα]

/-- The decomposition is a direct sum even for nonreduced relative root systems. -/
theorem BlockPairings.dimension (H : BlockPairings i s t e d₀ d₁ d₂ v σ)
    (hi : IsSplitTorus S.toGrp) (move : MaximalMove v σ r) :
    betweenDimension (CommGroupScheme.groupHom s ≫ i) (CommGroupScheme.groupHom e ≫ i) =
      betweenDimension (CommGroupScheme.groupHom s ≫ i) (CommGroupScheme.groupHom t ≫ i) +
      betweenDimension (CommGroupScheme.groupHom t ≫ i) (CommGroupScheme.groupHom e ≫ i) := by
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  have hind := (isInternal_weightSpace_of_isSplitTorus k G S hi i).submodule_iSupIndep
  have hd : Disjoint (crossings i s t) (crossings i t e) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2.2.le) hb.2.1
  rw [betweenDimension_eq hi, betweenDimension_eq hi, betweenDimension_eq hi,
    H.crossings_union move, iSup_union, ← Submodule.finrank_sup_add_finrank_inf_eq,
    (hind.disjoint_biSup_biSup hd).eq_bot, finrank_bot, add_zero]

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}

/-- Transport to the middle frame and remove the right Levi correction before counting. -/
theorem Positions.dimension (P : Positions i s t e χ ψ ξ a.rep b.rep)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (hi : IsSplitTorus S.toGrp)
    (p : LiftProduct a b w) (move : MaximalMove v σ r) :
    inversionDimension w = inversionDimension a + inversionDimension b := by
  have hξ : ξ = moved (CommGroupScheme.groupHom e ≫ i) b.rep := by
    rw [← P.target, ← moved_mul, mul_inv_cancel]
    simp only [moved, innerIso_one_hom, Category.comp_id]
  have hw : moved χ w.rep = moved (CommGroupScheme.groupHom s ≫ i) b.rep := by
    rw [p.rep, moved_mul, moved_levi (χ := χ) p.z.property, moved_mul, P.source]
  change betweenDimension (moved χ w.rep) ξ = betweenDimension (moved χ a.rep) ψ +
    betweenDimension (moved ψ b.rep) ξ
  rw [hw, P.source]
  generalize b.rep = g at hξ ⊢
  rw [hξ, P.middle, betweenDimension_moved, betweenDimension_moved]
  exact H.dimension hi move

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
