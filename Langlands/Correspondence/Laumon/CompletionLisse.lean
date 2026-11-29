import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CompletionConstants
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange
import Langlands.Correspondence.Laumon.FieldMonodromyLadicProof
import Mathlib.CategoryTheory.Skeletal

/-! # Lisse isomorphism classes across completion of an end trait -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Henniart.Laumon

open _root_.AlgebraicGeometry CategoryTheory FiniteRepresentation LocalNumerical

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "X" => LaurentSeries k
local notation "ΩX" => SeparableClosure X
local notation "K" => endField k
local notation "ΩK" => endGenericClosure k
local notation "L_K" => ProEtale.LisseSheaf ℓ (Spec (CommRingCat.of K))
local notation "L_X" => ProEtale.LisseSheaf ℓ (Spec (CommRingCat.of X))

/-- The map on generic points induced by the inclusion into the completed field. -/
def endCompletionMap : Spec (.of X) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K X))

/-- The pullback of arithmetic lisse sheaves from the henselian to the completed end field. -/
def endCompletionLisseFunctor : L_K ⥤ L_X where
  obj G := G.upperStar ℓ (endCompletionMap k)
  map f := ObjectProperty.homMk ((ProEtale.adicUpperStar ℓ (endCompletionMap k)).map f.hom)
  map_id G := by
    apply ObjectProperty.hom_ext
    exact (ProEtale.adicUpperStar ℓ (endCompletionMap k)).map_id G.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (ProEtale.adicUpperStar ℓ (endCompletionMap k)).map_comp f.hom g.hom

/-- The stalk identification realizes completion pullback as restriction along
the actual comparison of absolute Galois groups. -/
def endCompletionMonodromyEquiv (G : L_K) :
    FiniteRepresentation.Equiv
      ((fieldMonodromyRepresentation ℓ K ΩK G).restrict (completionRestriction k))
      (fieldMonodromyRepresentation ℓ X ΩX ((endCompletionLisseFunctor k ℓ).obj G)) := by
  let i : ΩK →ₐ[K] ΩX := (endGenericClosure k).val
  change Representation.Equiv ((fieldMonodromy ℓ K ΩK G).comp (completionRestriction k))
    (fieldMonodromy ℓ X ΩX (G.upperStar ℓ (Spec.map (CommRingCat.ofHom (algebraMap K X)))))
  refine Representation.Equiv.mk (fieldMonodromyBaseChange (L := X) (l := ℓ) i G) ?_
  intro g
  exact LinearMap.ext (fieldMonodromyBaseChange_commutes i G (completionRestriction k g) g
    (completionRestriction_apply k g))

/-- Completion pullback preserves the dimension of the monodromy stalk. -/
theorem rank_endCompletionLisseFunctor_obj (G : L_K) :
    (fieldMonodromyRepresentation ℓ X ΩX ((endCompletionLisseFunctor k ℓ).obj G)).rank =
      (fieldMonodromyRepresentation ℓ K ΩK G).rank :=
  (rank_eq_of_equiv (endCompletionMonodromyEquiv k ℓ G)).symm

/-- A lisse sheaf on the henselian end is simple if and only if its pullback is simple. -/
theorem simple_endCompletionLisseFunctor_obj_iff (G : L_K) :
    Simple ((endCompletionLisseFunctor k ℓ).obj G) ↔ Simple G := by
  let e := endCompletionMonodromyEquiv k ℓ G
  refine (simple_iff_isIrreducible_fieldMonodromy ℓ
    (fieldGaloisToAut_isHomeomorph X ΩX).surjective _).trans ?_
  refine (Representation.Equiv.isIrreducible_iff e).symm.trans ?_
  exact (Representation.isIrreducible_comp_iff (completionRestriction k)
    (henselianCompletionGalois k).surjective).trans
    (simple_iff_isIrreducible_fieldMonodromy ℓ
      (fieldGaloisToAut_isHomeomorph K ΩK).surjective G).symm

private def equiv_of_surjective_restriction {D U V : Type*} [Field D] [Monoid U] [Monoid V]
    {A B : FiniteRepresentation D U} (f : V →* U) (hf : Function.Surjective f)
    (e : FiniteRepresentation.Equiv (A.restrict f) (B.restrict f)) :
    FiniteRepresentation.Equiv A B := by
  refine Representation.Equiv.mk e.toLinearEquiv ?_
  intro g
  obtain ⟨σ, rfl⟩ := hf g
  exact e.isIntertwining' σ

/-- Isomorphism of completed pullbacks reflects isomorphism of the henselian sheaves. -/
theorem nonempty_iso_endCompletionLisseFunctor_obj_iff (G H : L_K) :
    Nonempty ((endCompletionLisseFunctor k ℓ).obj G ≅ (endCompletionLisseFunctor k ℓ).obj H) ↔
      Nonempty (G ≅ H) := by
  constructor
  · rintro ⟨i⟩
    let e := equivOfIso ((fieldMonodromyFunctor ℓ X ΩX).mapIso i)
    let r := (endCompletionMonodromyEquiv k ℓ G).trans
      (e.trans (endCompletionMonodromyEquiv k ℓ H).symm)
    let F := fieldMonodromyFunctor ℓ K ΩK
    let : F.Full := fieldMonodromyFunctor_full ℓ (fieldGaloisToAut_isHomeomorph K ΩK).surjective
    let : F.Faithful := fieldMonodromyFunctor_faithful ℓ K ΩK
    exact ⟨F.preimageIso (isoOfEquiv
      (equiv_of_surjective_restriction (completionRestriction k) (henselianCompletionGalois k).surjective r))⟩
  · rintro ⟨i⟩
    exact ⟨(endCompletionLisseFunctor k ℓ).mapIso i⟩

/-- Every arithmetic lisse sheaf on the completed end is isomorphic to a pullback. -/
theorem endCompletionLisseFunctor_essSurj : (endCompletionLisseFunctor k ℓ).EssSurj where
  mem_essImage G := by
    let δ := (fieldGaloisToAut K ΩK).comp (completionRestriction k)
    have hδ : IsHomeomorph δ :=
      (fieldGaloisToAut_isHomeomorph K ΩK).comp (henselianCompletionGalois k)
    let A := fieldMonodromyRepresentation ℓ X ΩX G
    have hcA : IsLadicContinuous ℓ A := isLadicContinuous_fieldMonodromyRepresentation ℓ
      (fieldGaloisToAut_isHomeomorph X ΩX).continuous G
    obtain ⟨H, e, he⟩ := (fieldMonodromy_isEquivalenceAt ℓ K ΩK).essSurj_comp
      δ hδ A A.representation ((isLadicContinuous_iff ℓ A).mp hcA)
    let r : FiniteRepresentation.Equiv
        ((fieldMonodromyRepresentation ℓ K ΩK H).restrict (completionRestriction k)) A := by
      change Representation.Equiv ((fieldMonodromy ℓ K ΩK H).comp (completionRestriction k))
        (fieldMonodromy ℓ X ΩX G)
      exact Representation.Equiv.mk e fun g => LinearMap.ext (he g)
    let F := fieldMonodromyFunctor ℓ X ΩX
    let : F.Full := fieldMonodromyFunctor_full ℓ (fieldGaloisToAut_isHomeomorph X ΩX).surjective
    let : F.Faithful := fieldMonodromyFunctor_faithful ℓ X ΩX
    exact ⟨H, ⟨F.preimageIso (isoOfEquiv ((endCompletionMonodromyEquiv k ℓ H).symm.trans r))⟩⟩

/-- Completion pullback induces an equivalence on the genuine lisse isomorphism classes. -/
def endCompletionLisseClassEquiv : Skeleton L_K ≃ Skeleton L_X := by
  let F := endCompletionLisseFunctor k ℓ
  let : F.EssSurj := endCompletionLisseFunctor_essSurj k ℓ
  refine _root_.Equiv.ofBijective F.mapSkeleton.obj ⟨?_, F.mapSkeleton_surjective⟩
  intro x y h
  let A := (fromSkeleton L_K).obj x
  let B := (fromSkeleton L_K).obj y
  have hs : toSkeleton (F.obj A) = toSkeleton (F.obj B) := h
  have hAB := toSkeleton_eq_toSkeleton_iff.mpr
    ((nonempty_iso_endCompletionLisseFunctor_obj_iff k ℓ A B).mp (toSkeleton_eq_toSkeleton_iff.mp hs))
  exact (toSkeleton_fromSkeleton_obj x).symm.trans (hAB.trans (toSkeleton_fromSkeleton_obj y))

/-- The equivalence on isomorphism classes is given by actual pullback. -/
theorem endCompletionLisseClassEquiv_toSkeleton (G : L_K) :
    endCompletionLisseClassEquiv k ℓ (toSkeleton G) =
      toSkeleton ((endCompletionLisseFunctor k ℓ).obj G) :=
  (endCompletionLisseFunctor k ℓ).mapSkeleton_obj_toSkeleton G

end Langlands.Henniart.Laumon
