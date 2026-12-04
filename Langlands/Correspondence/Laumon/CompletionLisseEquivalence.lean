import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CompletionLisse
import Langlands.Correspondence.Laumon.FieldMonodromySimpleClasses

/-! # Completion pullback of lisse sheaves is an equivalence

Pullback of arithmetic lisse sheaves along `Spec (LaurentSeries k) → Spec (endField k)` is an
equivalence of categories, and it restricts to an equivalence of the full subcategories of
simple lisse sheaves. Faithfulness and fullness are read off on stalks through
`endCompletionMonodromyEquiv`, the surjectivity of `completionRestriction k` and the full
faithfulness of field monodromy; essential surjectivity is `endCompletionLisseFunctor_essSurj`.
-/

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

/-- The stalk identification of completion pullback is natural in the lisse sheaf. -/
theorem endCompletionMonodromyEquiv_naturality {G H : L_K} (a : G ⟶ H)
    (v : fieldMonodromyRepresentation ℓ K ΩK G) :
    (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv (lisseStalkMap ℓ K ΩK a v) =
      lisseStalkMap ℓ X ΩX ((endCompletionLisseFunctor k ℓ).map a)
        ((endCompletionMonodromyEquiv k ℓ G).toLinearEquiv v) :=
  fieldMonodromyBaseChange_naturality (L := X) (endGenericClosure k).val a v

/-- Completion pullback of lisse sheaves is faithful. -/
theorem endCompletionLisseFunctor_faithful : (endCompletionLisseFunctor k ℓ).Faithful where
  map_injective {G H} a b h := by
    apply (fieldMonodromy_isEquivalenceAt ℓ K ΩK).ext_of_lisseStalkMap
    apply LinearMap.ext
    intro v
    apply (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.injective
    have ha := endCompletionMonodromyEquiv_naturality k ℓ a v
    have hb := endCompletionMonodromyEquiv_naturality k ℓ b v
    rw [h] at ha
    exact ha.trans hb.symm

private theorem completion_transport_intertwining {G H : L_K}
    (φ : (endCompletionLisseFunctor k ℓ).obj G ⟶ (endCompletionLisseFunctor k ℓ).obj H)
    (g : Gal(ΩX/X)) (v : fieldMonodromyRepresentation ℓ K ΩK G) :
    (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.symm
        (lisseStalkMap ℓ X ΩX φ ((endCompletionMonodromyEquiv k ℓ G).toLinearEquiv
          (fieldMonodromy ℓ K ΩK G (completionRestriction k g) v))) =
      fieldMonodromy ℓ K ΩK H (completionRestriction k g)
        ((endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.symm
          (lisseStalkMap ℓ X ΩX φ ((endCompletionMonodromyEquiv k ℓ G).toLinearEquiv v))) := by
  have hG : (endCompletionMonodromyEquiv k ℓ G).toLinearEquiv
        (fieldMonodromy ℓ K ΩK G (completionRestriction k g) v) =
      fieldMonodromy ℓ X ΩX ((endCompletionLisseFunctor k ℓ).obj G) g
        ((endCompletionMonodromyEquiv k ℓ G).toLinearEquiv v) :=
    LinearMap.congr_fun ((endCompletionMonodromyEquiv k ℓ G).isIntertwining' g) v
  have hH : ∀ w, (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv
        (fieldMonodromy ℓ K ΩK H (completionRestriction k g) w) =
      fieldMonodromy ℓ X ΩX ((endCompletionLisseFunctor k ℓ).obj H) g
        ((endCompletionMonodromyEquiv k ℓ H).toLinearEquiv w) :=
    fun w => LinearMap.congr_fun ((endCompletionMonodromyEquiv k ℓ H).isIntertwining' g) w
  calc _ = (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.symm
        (lisseStalkMap ℓ X ΩX φ (fieldMonodromy ℓ X ΩX ((endCompletionLisseFunctor k ℓ).obj G) g
          ((endCompletionMonodromyEquiv k ℓ G).toLinearEquiv v))) :=
        congrArg (fun x => (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.symm
          (lisseStalkMap ℓ X ΩX φ x)) hG
    _ = (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.symm
        (fieldMonodromy ℓ X ΩX ((endCompletionLisseFunctor k ℓ).obj H) g
          (lisseStalkMap ℓ X ΩX φ ((endCompletionMonodromyEquiv k ℓ G).toLinearEquiv v))) :=
        congrArg (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.symm
          (ProEtale.LisseMonodromy.rep_naturality _ _ φ (fieldGaloisToAut X ΩX g) _)
    _ = _ := by
        refine (LinearEquiv.symm_apply_eq _).mpr ?_
        refine Eq.trans ?_ (hH _).symm
        exact congrArg _ ((endCompletionMonodromyEquiv k ℓ H).toLinearEquiv.apply_symm_apply _).symm

/-- Completion pullback of lisse sheaves is full. -/
theorem endCompletionLisseFunctor_full : (endCompletionLisseFunctor k ℓ).Full where
  map_surjective {G H} φ := by
    let eG := (endCompletionMonodromyEquiv k ℓ G).toLinearEquiv
    let eH := (endCompletionMonodromyEquiv k ℓ H).toLinearEquiv
    let t : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K ΩK) G →ₗ[PadicAlgCl ℓ]
        ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K ΩK) H :=
      eH.symm.toLinearMap ∘ₗ lisseStalkMap ℓ X ΩX φ ∘ₗ eG.toLinearMap
    have ht : ∀ σ v, t (fieldMonodromy ℓ K ΩK G σ v) = fieldMonodromy ℓ K ΩK H σ (t v) :=
      (henselianCompletionGalois k).surjective.forall.mpr fun g v =>
        completion_transport_intertwining k ℓ φ g v
    let MK := fieldMonodromyFunctor ℓ K ΩK
    let : MK.Full := fieldMonodromyFunctor_full ℓ (fieldGaloisToAut_isHomeomorph K ΩK).surjective
    obtain ⟨a, ha⟩ := MK.map_surjective ((FiniteRepresentation.homEquiv _ _).symm
      (t.intertwiningMap_of_isIntertwiningMap (fieldMonodromy ℓ K ΩK G) (fieldMonodromy ℓ K ΩK H)
        ht))
    refine ⟨a, ?_⟩
    apply (fieldMonodromy_isEquivalenceAt ℓ X ΩX).ext_of_lisseStalkMap
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eG.surjective w
    have hv : lisseStalkMap ℓ K ΩK a v = t v :=
      congrArg (fun m => (FiniteRepresentation.homEquiv (fieldMonodromyRepresentation ℓ K ΩK G)
        (fieldMonodromyRepresentation ℓ K ΩK H) m) v) ha
    exact (endCompletionMonodromyEquiv_naturality k ℓ a v).symm.trans
      ((congrArg eH hv).trans (eH.apply_symm_apply _))

/-- Completion pullback of lisse sheaves from the henselian end field `endField k` to
`LaurentSeries k` is an equivalence of categories. -/
theorem endCompletionLisseFunctor_isEquivalence :
    (endCompletionLisseFunctor k ℓ).IsEquivalence where
  faithful := endCompletionLisseFunctor_faithful k ℓ
  full := endCompletionLisseFunctor_full k ℓ
  essSurj := endCompletionLisseFunctor_essSurj k ℓ

/-- Completion pullback as an equivalence of categories of lisse sheaves. -/
def endCompletionLisseEquivalence : L_K ≌ L_X :=
  let := endCompletionLisseFunctor_isEquivalence k ℓ
  (endCompletionLisseFunctor k ℓ).asEquivalence

@[simp]
theorem endCompletionLisseEquivalence_functor :
    (endCompletionLisseEquivalence k ℓ).functor = endCompletionLisseFunctor k ℓ :=
  rfl

/-- Completion pullback of simple lisse sheaves, as a functor of full subcategories. -/
def endCompletionSimpleFunctor :
    SimpleFieldLisseSheaves ℓ K ⥤ SimpleFieldLisseSheaves ℓ X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ endCompletionLisseFunctor k ℓ)
    fun G => (simple_endCompletionLisseFunctor_obj_iff k ℓ G.obj).mpr G.property

/-- Completion pullback of simple lisse sheaves is an equivalence of categories. -/
theorem endCompletionSimpleFunctor_isEquivalence :
    (endCompletionSimpleFunctor k ℓ).IsEquivalence := by
  let := endCompletionLisseFunctor_faithful k ℓ
  let := endCompletionLisseFunctor_full k ℓ
  refine
    { faithful := ⟨fun {G H} a b h => ?_⟩
      full := ⟨fun {G H} φ => ?_⟩
      essSurj := ⟨fun G => ?_⟩ }
  · exact ObjectProperty.hom_ext _
      ((endCompletionLisseFunctor k ℓ).map_injective (congrArg (·.hom) h))
  · obtain ⟨a, ha⟩ := (endCompletionLisseFunctor k ℓ).map_surjective φ.hom
    exact ⟨ObjectProperty.homMk a, ObjectProperty.hom_ext _ ha⟩
  · let := endCompletionLisseFunctor_essSurj k ℓ
    let H := (endCompletionLisseFunctor k ℓ).objPreimage G.obj
    have hG : Simple G.obj := G.property
    have hPH : Simple ((endCompletionLisseFunctor k ℓ).obj H) :=
      Simple.of_iso ((endCompletionLisseFunctor k ℓ).objObjPreimageIso G.obj)
    have hH : Simple H := (simple_endCompletionLisseFunctor_obj_iff k ℓ H).mp hPH
    exact ⟨⟨H, hH⟩, ⟨ObjectProperty.isoMk _
      ((endCompletionLisseFunctor k ℓ).objObjPreimageIso G.obj)⟩⟩

/-- Completion pullback of simple lisse sheaves as an equivalence of categories. -/
def endCompletionSimpleEquivalence :
    SimpleFieldLisseSheaves ℓ K ≌ SimpleFieldLisseSheaves ℓ X :=
  let := endCompletionSimpleFunctor_isEquivalence k ℓ
  (endCompletionSimpleFunctor k ℓ).asEquivalence

@[simp]
theorem endCompletionSimpleEquivalence_functor :
    (endCompletionSimpleEquivalence k ℓ).functor = endCompletionSimpleFunctor k ℓ :=
  rfl

end Langlands.Henniart.Laumon
