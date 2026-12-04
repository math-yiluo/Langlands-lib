import Langlands.Representation.Aubert.General.SupportCategoryExactnessReduction
import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Representation.Smooth.LengthTwoEndpoints

/-! # Exact-functor replacement for linked products of length two -/

noncomputable section

namespace Langlands.Classification

open CategoryTheory CategoryTheory.Limits SmoothRep
open Aubert.General.ExactnessDetection

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  (F : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
  (hF : MapsShortExact F)
  {A B U : SmoothRep.{0, uG, uV} ℂ G} {X : SmoothRep.{0, uH, uV} ℂ H}

private theorem nontrivial_image_of_ne_zero (f : A ⟶ B) (hf : hom f ≠ 0) :
    Nontrivial (image f) := by
  by_contra ht
  let h := not_nontrivial_iff_subsingleton.mp ht
  apply hf
  apply Representation.IntertwiningMap.ext
  exact LinearMap.ext fun x => congrArg Subtype.val
    (h.elim (hom (imageProjection f) x) 0)

private theorem nontrivial_kernel_of_not_injective (f : A ⟶ B)
    (hf : ¬ Function.Injective (hom f)) : Nontrivial (kernel f) := by
  by_contra ht
  let h := not_nontrivial_iff_subsingleton.mp ht
  apply hf
  exact (injective_iff_map_eq_zero (hom f)).mpr fun x hx =>
    congrArg Subtype.val (h.elim ⟨x, hx⟩ 0)

private theorem nontrivial_cokernel_of_not_surjective (f : B ⟶ A)
    (hf : ¬ Function.Surjective (hom f)) : Nontrivial (cokernel f) := by
  by_contra ht
  let h := not_nontrivial_iff_subsingleton.mp ht
  apply hf
  intro x
  have hx : hom (cokernelπ f) x = 0 := h.elim _ _
  exact (Submodule.Quotient.mk_eq_zero (hom f).range.toSubmodule).mp hx

private theorem kernel_image_shortExact (f : A ⟶ B) :
    IsShortExact (hom (kernelι f)) (hom (imageProjection f)) :=
  ⟨subtype_injective _ _, imageProjection_surjective f,
    (Submodule.range_subtype _).trans (LinearMap.ker_rangeRestrict _).symm⟩

private theorem image_cokernel_shortExact (f : B ⟶ A) :
    IsShortExact (hom (imageι f)) (hom (cokernelπ f)) :=
  ⟨subtype_injective _ _, mkQ_surjective _ _,
    (Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm⟩

/-- For a nonzero intertwiner `f` that is not injective, out of a length-two
representation `A` with irreducible socle `U`: an isomorphism from the kernel of
`f` to `U`. -/
def kernelIsoSocleOfNotInjective
    (hA : repLength A.representation = 2)
    (hU : IsIrreducibleSocle A.representation U.representation)
    (f : A ⟶ B) (hf : hom f ≠ 0) (hinj : ¬ Function.Injective (hom f)) :
    SmoothRep.kernel f ≅ U :=
  mkIso (Classical.choice (hU.nonempty_equiv_of_subrepresentation
    (isIrreducible_endpoints_of_shortExact_length_two (kernel_image_shortExact f) hA
      (nontrivial_kernel_of_not_injective f hinj) (nontrivial_image_of_ne_zero f hf)).1
    (hom (kernelι f)) (subtype_injective _ _)))

/-- For a nonzero intertwiner `f` that is not surjective, into a length-two
representation `A` with irreducible head `U`: an isomorphism from the cokernel
of `f` to `U`. -/
def cokernelIsoHeadOfNotSurjective
    (hA : repLength A.representation = 2)
    (hU : IsIrreducibleHead A.representation U.representation)
    (f : B ⟶ A) (hf : hom f ≠ 0) (hsurj : ¬ Function.Surjective (hom f)) :
    SmoothRep.cokernel f ≅ U :=
  mkIso (Classical.choice (hU.nonempty_equiv_of_quotient
    (isIrreducible_endpoints_of_shortExact_length_two (image_cokernel_shortExact f) hA
      (nontrivial_image_of_ne_zero f hf) (nontrivial_cokernel_of_not_surjective f hsurj)).2
    (hom (cokernelπ f)) (mkQ_surjective _ _)))

include hF in
/-- An irreducible embedding into the exact image of a length-two product
survives in the image of its strong socle or in the image of any representation
receiving a nonzero map from the product. -/
theorem isSubrepresentation_of_lengthTwo_replacement
    (hA : repLength A.representation = 2)
    (hU : IsIrreducibleSocle A.representation U.representation)
    (f : A ⟶ B) (hf : hom f ≠ 0) (hX : X.IsIrreducible)
    (h : IsSubrepresentation X (F.obj A)) :
    IsSubrepresentation X (F.obj U) ∨ IsSubrepresentation X (F.obj B) := by
  obtain ⟨j, hj⟩ := h
  by_cases hinj : Function.Injective (hom f)
  · exact Or.inr ⟨j ≫ F.map f, (map_injective F hF f hinj).comp hj⟩
  let i := kernelι f
  let p := imageProjection f
  let k := imageι f
  have hex : IsShortExact (hom i) (hom p) := kernel_image_shortExact f
  have hmap := hF i p hex
  by_cases hjp : hom (j ≫ F.map p) = 0
  · have hip : F.map i ≫ F.map p = 0 := by
      apply hom_ext'
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      have hx : hom (F.map i) x ∈ LinearMap.range (hom (F.map i)).toLinearMap := ⟨x, rfl⟩
      rw [hmap.2.2] at hx
      exact hx
    let C := isLimitKernelForkOfRangeEq (F.map i) (F.map p) hip hmap.1 hmap.2.2
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' C j (hom_ext' hjp)
    have hcomp : l ≫ F.map i = j := hl
    have hcomp' : (hom (F.map i)).comp (hom l) = hom j := by rw [← SmoothRep.hom_comp, hcomp]
    have hl' : Function.Injective (hom l) := by
      intro x y heq
      apply hj
      rw [← hcomp']
      exact congrArg (hom (F.map i)) heq
    let d := F.mapIso (kernelIsoSocleOfNotInjective hA hU f hf hinj)
    exact Or.inl ⟨l ≫ d.hom, (hom_hom_injective d).comp hl'⟩
  · let : X.representation.IsIrreducible := hX
    have hjp' := (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right hjp
    have hk := map_injective F hF k (subtype_injective _ _)
    exact Or.inr ⟨(j ≫ F.map p) ≫ F.map k, hk.comp hjp'⟩

include hF in
/-- The quotient version uses the strong head and a nonzero map into the
length-two product. -/
theorem isQuotient_of_lengthTwo_replacement
    (hA : repLength A.representation = 2)
    (hU : IsIrreducibleHead A.representation U.representation)
    (f : B ⟶ A) (hf : hom f ≠ 0) (hX : X.IsIrreducible)
    (h : IsQuotient X (F.obj A)) :
    IsQuotient X (F.obj U) ∨ IsQuotient X (F.obj B) := by
  obtain ⟨g, hg⟩ := h
  by_cases hsurj : Function.Surjective (hom f)
  · exact Or.inr ⟨F.map f ≫ g, hg.comp (map_surjective F hF f hsurj)⟩
  let p := imageProjection f
  let i := imageι f
  let q := cokernelπ f
  have hex : IsShortExact (hom i) (hom q) := image_cokernel_shortExact f
  have hmap := hF i q hex
  by_cases hig : hom (F.map i ≫ g) = 0
  · have hker : LinearMap.ker (hom (F.map q)).toLinearMap ≤ (hom g).toLinearMap.ker := by
      rw [← hmap.2.2]
      rintro _ ⟨x, rfl⟩
      exact congrArg (fun a => a x) hig
    let l := LinearMap.liftOfSurjective (f := (hom (F.map q)).toLinearMap) hmap.2.1
      ⟨(hom g).toLinearMap, hker⟩
    have hl (x : F.obj A) : l (hom (F.map q) x) = hom g x := by
      exact LinearMap.equivOfSurjective_apply hmap.2.1 hker
    let L : (F.obj (SmoothRep.cokernel f)).representation.IntertwiningMap X.representation :=
      { toLinearMap := l
        isIntertwining' := fun a => LinearMap.ext fun y => by
          obtain ⟨x, rfl⟩ := hmap.2.1 y
          simp only [LinearMap.comp_apply, ← (hom (F.map q)).isIntertwining, hl,
            (hom g).isIntertwining] }
    have hL : Function.Surjective L := fun y => by
      obtain ⟨x, hx⟩ := hg y
      exact ⟨hom (F.map q) x, (hl x).trans hx⟩
    let d := F.mapIso (cokernelIsoHeadOfNotSurjective hA hU f hf hsurj)
    exact Or.inl ⟨d.inv ≫ ofHom L, hL.comp (hom_hom_surjective d.symm)⟩
  · let : X.representation.IsIrreducible := hX
    have hig' := (Representation.IsIrreducible.surjective_or_eq_zero _).resolve_right hig
    have hp := map_surjective F hF p (imageProjection_surjective f)
    exact Or.inr ⟨F.map p ≫ (F.map i ≫ g), hig'.comp hp⟩

end Langlands.Classification
