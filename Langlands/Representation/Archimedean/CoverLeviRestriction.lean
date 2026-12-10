import Langlands.Representation.Archimedean.CoverIwasawa
import Langlands.Representation.RealReductive.MinimalRefinementLevi
import Mathlib.Topology.LocalAtTarget

/-! # Restriction of a finite central cover to a Levi -/

noncomputable section

namespace Langlands.RealReductive

open _root_.Topology

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]

/-- The restriction of a covering homomorphism to the full preimage of a subgroup. -/
def subgroupCover (p : E →* G) (M : Subgroup G) : M.comap p →* M where
  toFun x := ⟨p (x : E), x.property⟩
  map_one' := Subtype.ext (map_one p)
  map_mul' x y := Subtype.ext (map_mul p (x : E) (y : E))

/-- Restricting to the full preimage preserves the finite central covering property. -/
theorem IsFiniteCentralCover.subgroupCover {p : E →* G} (hp : IsFiniteCentralCover p)
    (M : Subgroup G) : IsFiniteCentralCover (subgroupCover p M) where
  surjective := (M : Set G).restrictPreimage_surjective hp.surjective
  isLocalHomeomorph := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨U, hU, hEmb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hp.isLocalHomeomorph (x : E)
    obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.mp hU
    let B : Set (M.comap p) := Subtype.val ⁻¹' W
    have hB : IsOpen B := hWopen.preimage continuous_subtype_val
    refine ⟨B, hB.mem_nhds hxW, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact hp.isLocalHomeomorph.continuous.restrictPreimage.comp continuous_subtype_val
    · intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : U => (z : E)) (@hEmb.injective
        ⟨a.val.val, hWU a.property⟩ ⟨b.val.val, hWU b.property⟩
        (congrArg Subtype.val hab))
    · exact (hp.isLocalHomeomorph.isOpenMap.restrictPreimage (M : Set G)).comp
        hB.isOpenMap_subtype_val
  finite_ker := by
    have he : ((RealReductive.subgroupCover p M).ker : Set (M.comap p)) =
        Subtype.val ⁻¹' (p.ker : Set E) := by
      ext x
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [he]
    exact hp.finite_ker.preimage Subtype.val_injective.injOn
  ker_le_center := by
    intro a ha
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp (hp.ker_le_center (congrArg Subtype.val ha))) (b : E)

namespace ParabolicPair

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable [IsTopologicalGroup E] [IsTopologicalGroup G]
  {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}

/-- The ambient minimal pair and the minimal pair on the Levi have the same
compact zero Levi after the inclusion into the ambient group. -/
theorem map_zeroLeviRefinement_zeroLeviSubgroup (h : P.IsMinimalRefinement S) :
    (zeroLeviRefinement h).zeroLeviSubgroup.map P.zeroLeviSubgroup.subtype = S.zeroLeviSubgroup := by
  let T := zeroLeviRefinement h
  have hT : IsMinimalParabolicPair T := (isMinimal_iff_isMinimalParabolicPair T).mp
    (isMinimal_zeroLeviRefinement h)
  have hS : IsMinimalParabolicPair S := (isMinimal_iff_isMinimalParabolicPair S).mp h.1
  rw [T.zeroLeviSubgroup_eq_inf_of_minimal hT, S.zeroLeviSubgroup_eq_inf_of_minimal hS,
    P.zeroLevi_maximalCompact]
  ext g
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, hm.2⟩
    intro H hH
    rw [← splitPart_sup_zeroLeviRefinement h] at hH
    obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hH
    exact (R.ad (m : G)).map_add X Y |>.trans (congrArg₂ (· + ·) (m.property.1 X hX) (hm.1 Y hY))
  · intro hg
    let m : P.zeroLeviSubgroup := ⟨g, ⟨fun X hX => hg.1 X (h.2.1 hX),
      fun χ hχ => P.sq_eq_one_of_mem_maximalCompact χ hχ _ hg.2⟩⟩
    exact ⟨m, ⟨fun Y hY => hg.1 Y hY.1, hg.2⟩, rfl⟩

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The compact inducing groups agree under restriction to the lifted Levi. -/
theorem map_zeroLeviRefinement_coverM (p : E →* G) (h : P.IsMinimalRefinement S) :
    ((zeroLeviRefinement h).coverM (subgroupCover p P.zeroLeviSubgroup)).map
        (P.coverM p).subtype = S.coverM p := by
  ext g
  change (∃ x : P.coverM p, subgroupCover p P.zeroLeviSubgroup x ∈
    (zeroLeviRefinement h).zeroLeviSubgroup ∧ (x : E) = g) ↔ p g ∈ S.zeroLeviSubgroup
  rw [← map_zeroLeviRefinement_zeroLeviSubgroup h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨subgroupCover p P.zeroLeviSubgroup x, hx, rfl⟩
  · rintro ⟨m, hm, hmg⟩
    let x : P.coverM p := ⟨g, by
      change p g ∈ P.zeroLeviSubgroup
      rw [← hmg]
      exact m.property⟩
    have he : subgroupCover p P.zeroLeviSubgroup x = m := Subtype.ext hmg.symm
    exact ⟨x, he.symm ▸ hm, rfl⟩

end ParabolicPair

end Langlands.RealReductive
