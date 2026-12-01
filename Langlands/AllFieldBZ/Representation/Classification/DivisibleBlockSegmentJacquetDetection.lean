import Langlands.AllField.Representation.CuspidalSupport.LocalFieldMinimalRefinedJacquetProof
import Langlands.AllField.Representation.CuspidalSupport.RefinedJacquetLengthProof
import Langlands.AllField.Representation.Parabolic.FlattenedJacquetQuotientProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.NonassociatedJacquetSubquotientsProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.JacquetDetectingFamilyLengthProof
import Langlands.Representation.Classification.SegmentSocleJacquetReduction

/-! Equal-size refinement detection in the normalized Jacquet module. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.AllFieldBZ.Classification.DivisibleBlockSegmentJacquet

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory
open Langlands.CuspidalSupport (IsLeviQuasicuspidal LevisAssociated)
open Langlands.Classification.SegmentSocleJacquetReduction (compMap
  exists_injective_surjective_of_pullback size_eq_of_levisAssociated_uniform
  refinement_eq_of_size_eq eq_uniform_of_size_eq)

universe uF uV

section CuspidalBlocks

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The normalized refined Jacquet module of `X` along `S`, pulled back to the Levi of
the flattened shape `C.flatten S` along the flattened Levi equivalence. -/
def flattenedRefinedJacquet {n : ℕ} (C : BlockShape n) (S : BlockRefinement C) :
    letI := T.topology
    SmoothRep.{0, uF, uV} ℂ (C.Levi F.Carrier) →
      SmoothRep.{0, uF, uV} ℂ ((C.flatten S).Levi F.Carrier) :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  fun X => SmoothRep.of
    ((T.normalizedRefinedJacquet C S X.representation).comp
      (flattenedLeviEquiv F.Carrier C S).toMonoidHom)
    (isSmooth_comp _ (flattenedLeviEquivContinuous F.Carrier C S).continuous
      ((T.normalizedRefinedJacquetFunctor C S).obj X).isSmooth)

/-- The refined Jacquet map between pulled-back refined Jacquet modules. -/
def flattenedRefinedJacquetMap {n : ℕ} (C : BlockShape n) (S : BlockRefinement C) :
    letI := T.topology
    ∀ {X Y : SmoothRep.{0, uF, uV} ℂ (C.Levi F.Carrier)}, (X ⟶ Y) →
      (flattenedRefinedJacquet T C S X ⟶ flattenedRefinedJacquet T C S Y) :=
  letI := T.topology
  fun f => SmoothRep.ofHom
    (compMap (flattenedLeviEquiv F.Carrier C S).toMonoidHom
      (T.normalizedRefinedJacquetMap C S (SmoothRep.hom f)))

theorem flattenedRefinedJacquetMap_injective {n : ℕ} (C : BlockShape n)
    (S : BlockRefinement C) :
    letI := T.topology
    ∀ {X Y : SmoothRep.{0, uF, uV} ℂ (C.Levi F.Carrier)} (f : X ⟶ Y),
      Function.Injective (SmoothRep.hom f) →
        Function.Injective (SmoothRep.hom (flattenedRefinedJacquetMap T C S f)) := by
  let := T.topology
  intro X Y f hf
  exact AllField.CuspidalSupport.RefinedJacquetLengthProof.map_injective T C S (SmoothRep.hom f) Y.isSmooth hf

theorem flattenedRefinedJacquetMap_surjective {n : ℕ} (C : BlockShape n)
    (S : BlockRefinement C) :
    letI := T.topology
    ∀ {X Y : SmoothRep.{0, uF, uV} ℂ (C.Levi F.Carrier)} (f : X ⟶ Y),
      Function.Surjective (SmoothRep.hom f) →
        Function.Surjective (SmoothRep.hom (flattenedRefinedJacquetMap T C S f)) := by
  let := T.topology
  intro X Y f hf x
  obtain ⟨w, rfl⟩ := Jacquet.mk_surjective Y.representation (refinedUnipotent F.Carrier C S) x
  obtain ⟨v, rfl⟩ := hf w
  exact ⟨refinedJacquetMk C S X.representation v, rfl⟩

/-- The flattened Jacquet quotient as a morphism of smooth representations. -/
def flattenedQuotient {n : ℕ} (C : BlockShape n) (S : BlockRefinement C) :
    letI := T.topology
    ∀ π : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier),
      (T.normalizedJacquetFunctor (C.flatten S)).obj π ⟶
        flattenedRefinedJacquet T C S ((T.normalizedJacquetFunctor C).obj π) :=
  letI := T.topology
  fun π => SmoothRep.ofHom (AllField.Parabolic.flattenedJacquetQuotientMap T C S π.representation)

theorem flattenedQuotient_surjective {n : ℕ} (C : BlockShape n) (S : BlockRefinement C) :
    letI := T.topology
    ∀ π : SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier),
      Function.Surjective (SmoothRep.hom (flattenedQuotient T C S π)) := by
  let := T.topology
  intro π
  exact AllField.CuspidalSupport.MinimalJacquet.flattenJacquetMap_surjective T C S π.representation

/-- Let `π` embed in the normalized induction of a quasicuspidal `ρ` from the
uniform shape `(r, …, r)`. Every nonzero subquotient `X` of a normalized Jacquet module
`r_C(π)` has a block refinement `S` of `C` into blocks of size `r` with nonzero refined
Jacquet module. -/
theorem exists_refinement_size_eq {m r : ℕ} (hr : 0 < r)
    (hH2 : AllFieldBZ.CuspidalSupport.NonassociatedJacquetSubquotientsTheorem.{uF, uV} F T (m * r)) :
    letI := T.topology
    ∀ (ρ : SmoothRep.{0, uF, uV} ℂ ((BlockShape.uniform m r hr).Levi F.Carrier)),
      IsLeviQuasicuspidal (BlockShape.uniform m r hr) ρ.representation →
    ∀ (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m * r) F.Carrier))
      (j : π ⟶ (T.normalizedParabolicInductionFunctor (BlockShape.uniform m r hr)).obj ρ),
      Function.Injective (SmoothRep.hom j) →
    ∀ (C : BlockShape (m * r)) (P X : SmoothRep.{0, uF, max uF uV} ℂ (C.Levi F.Carrier))
      (i : P ⟶ (T.normalizedJacquetFunctor C).obj π) (s : P ⟶ X),
      Function.Injective (SmoothRep.hom i) → Function.Surjective (SmoothRep.hom s) →
      Nontrivial X →
      ∃ S : BlockRefinement C, (∀ k, (C.flatten S).size k = r) ∧
        Nontrivial (RefinedJacquetModule C S X.representation) := by
  let := T.topology
  intro ρ hρ π j hj C P X i s hi hs hX
  obtain ⟨S, hne, hcusp⟩ := AllField.CuspidalSupport.localFieldMinimalRefinedJacquet.{uF, max uF uV}
    F.Carrier T _ C X hX
  refine ⟨S, fun k => ?_, hne⟩
  let Jf := T.normalizedJacquetFunctor (C.flatten S)
  obtain ⟨K, a, g, ha, hg⟩ := exists_injective_surjective_of_pullback
    (flattenedQuotient T C S π) (flattenedQuotient_surjective T C S π)
    (flattenedRefinedJacquetMap T C S i) (flattenedRefinedJacquetMap_injective T C S i hi)
  have hsub : SmoothRep.IsSubquotient (flattenedRefinedJacquet T C S X)
      (Jf.obj ((T.normalizedParabolicInductionFunctor (BlockShape.uniform m r hr)).obj ρ)) := by
    refine SmoothRep.isSubquotient_iff_exists.mpr
      ⟨K, a ≫ Jf.map j, g ≫ flattenedRefinedJacquetMap T C S s, ?_, ?_⟩
    · rw [SmoothRep.hom_comp]
      exact (AllFieldBZ.CuspidalSupport.JacquetDetectingFamilyLengthProof.jacquet_injective T (C.flatten S)
        (SmoothRep.hom j) hj).comp ha
    · rw [SmoothRep.hom_comp]
      exact (flattenedRefinedJacquetMap_surjective T C S s hs).comp hg
  have hassoc : LevisAssociated (F := F.Carrier) (BlockShape.uniform m r hr) (C.flatten S) := by
    by_contra hna
    have h0 := hH2 _ (C.flatten S) ρ hρ hna (flattenedRefinedJacquet T C S X) hsub hcusp
    exact not_subsingleton (RefinedJacquetModule C S X.representation) h0
  exact size_eq_of_levisAssociated_uniform hr hassoc k

end CuspidalBlocks

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Irreducibility of the uniform-block Jacquet module detects injectivity of
surjections onto nonzero quotients of coarser Jacquet modules. -/
theorem jacquet_map_injective {m r : ℕ} (hr : 0 < r)
    (hH2 : AllFieldBZ.CuspidalSupport.NonassociatedJacquetSubquotientsTheorem.{uF, uV} F T (m * r)) :
    letI := T.topology
    ∀ (ρ : SmoothRep.{0, uF, uV} ℂ ((BlockShape.uniform m r hr).Levi F.Carrier)),
      IsLeviQuasicuspidal (BlockShape.uniform m r hr) ρ.representation →
    ∀ (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m * r) F.Carrier))
      (j : π ⟶ (T.normalizedParabolicInductionFunctor (BlockShape.uniform m r hr)).obj ρ),
      Function.Injective (SmoothRep.hom j) →
      (∀ B : BlockShape (m * r), B = BlockShape.uniform m r hr →
        ((T.normalizedJacquetFunctor B).obj π).IsIrreducible) →
    ∀ (C : BlockShape (m * r)) (X : SmoothRep.{0, uF, max uF uV} ℂ (C.Levi F.Carrier))
      (φ : (T.normalizedJacquetFunctor C).obj π ⟶ X),
      Function.Surjective (SmoothRep.hom φ) → Nontrivial X →
      Function.Injective (SmoothRep.hom φ) := by
  let := T.topology
  intro ρ hρ π j hj hirr C X φ hφ hX
  refine (injective_iff_map_eq_zero (SmoothRep.hom φ)).mpr fun x hx => ?_
  by_contra hx0
  let K := (SmoothRep.hom φ).ker
  let ι := SmoothRep.subtype ((T.normalizedJacquetFunctor C).obj π) K
  have hY : Nontrivial (SmoothRep.subrepresentation ((T.normalizedJacquetFunctor C).obj π) K) :=
    ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨S, hS, hneY⟩ := exists_refinement_size_eq T hr hH2 ρ hρ π j hj C _ _ ι (𝟙 _)
    (SmoothRep.subtype_injective _ K) (fun y => ⟨y, rfl⟩) hY
  obtain ⟨S', hS', hneX⟩ := exists_refinement_size_eq T hr hH2 ρ hρ π j hj C _ X (𝟙 _) φ
    (fun _ _ h => h) hφ hX
  have hSS' : S = S' := refinement_eq_of_size_eq hr S S' hS hS'
  rw [← hSS'] at hneX
  have hB : C.flatten S = BlockShape.uniform m r hr := eq_uniform_of_size_eq hr _ hS
  have : Representation.IsIrreducible
      ((T.normalizedJacquetFunctor (C.flatten S)).obj π).representation := hirr _ hB
  let g := flattenedQuotient T C S π ≫ flattenedRefinedJacquetMap T C S φ
  have hg : Function.Surjective (SmoothRep.hom g) := by
    rw [SmoothRep.hom_comp]
    exact (flattenedRefinedJacquetMap_surjective T C S φ hφ).comp
      (flattenedQuotient_surjective T C S π)
  have hg0 : SmoothRep.hom g ≠ 0 := by
    intro h
    have : Nontrivial (flattenedRefinedJacquet T C S X) := hneX
    obtain ⟨t, ht⟩ := exists_ne (0 : flattenedRefinedJacquet T C S X)
    obtain ⟨w, hw⟩ := hg t
    exact ht (hw.symm.trans (DFunLike.congr_fun h w))
  have hginj : Function.Injective (SmoothRep.hom g) :=
    (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom g)).resolve_right hg0
  obtain ⟨y, hy⟩ := exists_ne (0 : RefinedJacquetModule C S
    (SmoothRep.subrepresentation ((T.normalizedJacquetFunctor C).obj π) K).representation)
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective _ (refinedUnipotent F.Carrier C S) y
  let z := SmoothRep.hom (flattenedRefinedJacquetMap T C S ι)
    (refinedJacquetMk C S
      (SmoothRep.subrepresentation ((T.normalizedJacquetFunctor C).obj π) K).representation v)
  have hz : z ≠ 0 := fun h => hy (flattenedRefinedJacquetMap_injective T C S ι
    (SmoothRep.subtype_injective _ K) (h.trans (map_zero _).symm))
  have hφz : SmoothRep.hom (flattenedRefinedJacquetMap T C S φ) z = 0 := by
    have hv : SmoothRep.hom φ (SmoothRep.hom ι v) = 0 := Subtype.property v
    change refinedJacquetMk C S X.representation (SmoothRep.hom φ (SmoothRep.hom ι v)) = 0
    rw [hv, map_zero]
  obtain ⟨w, hw⟩ := flattenedQuotient_surjective T C S π z
  have hgw : SmoothRep.hom g w = SmoothRep.hom g 0 := by
    rw [map_zero]
    change SmoothRep.hom (flattenedRefinedJacquetMap T C S φ)
      (SmoothRep.hom (flattenedQuotient T C S π) w) = 0
    rw [hw]
    exact hφz
  have hw0 : w = 0 := hginj hgw
  exact hz (hw.symm.trans (by rw [hw0, map_zero]))

end Langlands.AllFieldBZ.Classification.DivisibleBlockSegmentJacquet
