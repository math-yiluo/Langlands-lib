import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Functors on the full category of finite-length smooth representations -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
universe uG uH uV uW

namespace Langlands.SmoothRep

/-- The full subcategory used for finite-length Aubert duality. -/
def finiteLengthProperty (G : Type uG) [Group G] [TopologicalSpace G] :
    ObjectProperty (SmoothRep.{0,uG,uV} ℂ G) := fun X => X.HasFiniteLength

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

instance finiteLengthProperty_stableUnderRetracts :
    (finiteLengthProperty.{uG,uV} G).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    apply Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective r.i _ hY
    exact (mono_iff_injective _).mp (by infer_instance)

/-- Restrict a functor preserving group-algebra length finiteness at both ends. -/
def finiteLengthAction (F : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uH,uW} ℂ H)
    (hF : PreservesFiniteLength F) :
    (finiteLengthProperty.{uG,uV} G).FullSubcategory ⥤
      (finiteLengthProperty.{uH,uW} H).FullSubcategory :=
  (finiteLengthProperty H).lift ((finiteLengthProperty G).ι ⋙ F) (fun X => hF X.obj X.property)

variable {F : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uH,uW} ℂ H}

instance finiteLengthAction_additive [F.Additive] (hF : PreservesFiniteLength F) :
    (finiteLengthAction F hF).Additive where
  map_add {_X _Y f g} := ObjectProperty.hom_ext _ (F.map_add (f := f.hom) (g := g.hom))

instance finiteLengthAction_linear [F.Linear ℂ] (hF : PreservesFiniteLength F) :
    (finiteLengthAction F hF).Linear ℂ where
  map_smul f c := ObjectProperty.hom_ext _ (F.map_smul c f.hom)

/-- Short exactness on the full subcategory, tested by the underlying maps. -/
def ExactOnFiniteLength
    (D : (finiteLengthProperty.{uG,uV} G).FullSubcategory ⥤
      (finiteLengthProperty.{uH,uW} H).FullSubcategory) : Prop :=
  ∀ {X Y Z : (finiteLengthProperty.{uG,uV} G).FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
    IsShortExact (hom f.hom) (hom g.hom) →
      IsShortExact (hom (D.map f).hom) (hom (D.map g).hom)

theorem finiteLengthAction_exact (hF : PreservesFiniteLength F)
    (he : PreservesFiniteLengthShortExact F) : ExactOnFiniteLength (finiteLengthAction F hF) :=
  fun {X Y Z} f g => he f.hom g.hom X.property Y.property Z.property

namespace PreservesFiniteLengthShortExact
variable (he : PreservesFiniteLengthShortExact F)
include he

/-- Surjections between finite-length objects stay surjective. -/
theorem surjective_map {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ Y)
    (hX : X.HasFiniteLength) (hf : Function.Surjective (hom f)) :
    Function.Surjective (hom (F.map f)) := by
  have hK := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective
    (kernelι f) (subtype_injective _ _) hX
  have hY : Y.HasFiniteLength := hX.of_surjective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom f)) hf
  exact (he (kernelι f) f hK hX hY ⟨subtype_injective _ _, hf, Submodule.range_subtype _⟩).2.1

/-- Injections between finite-length objects stay injective. -/
theorem injective_map {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ Y)
    (hY : Y.HasFiniteLength) (hf : Function.Injective (hom f)) :
    Function.Injective (hom (F.map f)) := by
  have hX := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective f hf hY
  have hQ : (cokernel f).HasFiniteLength := hY.of_surjective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom (cokernelπ f)))
    (mkQ_surjective _ _)
  exact (he f _ hX hY hQ (isShortExact_cokernelπ f hf)).1

/-- A nonzero map stays nonzero if no irreducible quotient of its image is killed. -/
theorem map_ne_zero (hs : ∀ S, S.IsIrreducible → Nontrivial (F.obj S))
    {X Y : SmoothRep.{0,uG,uV} ℂ G} (f : X ⟶ Y) (hX : X.HasFiniteLength)
    (hY : Y.HasFiniteLength) (hf : f ≠ 0) : F.map f ≠ 0 := by
  have hv : ∃ v : X, hom f v ≠ 0 := by
    by_contra hn
    apply hf
    exact hom_ext' (Representation.IntertwiningMap.ext (LinearMap.ext fun v =>
      Classical.not_not.mp (not_exists.mp hn v)))
  obtain ⟨v, hv⟩ := hv
  let : Nontrivial (image f) :=
    ⟨⟨⟨hom f v, ⟨v, rfl⟩⟩, 0, fun e => hv (congrArg Subtype.val e)⟩⟩
  let p : X ⟶ image f := ofHom {
    toLinearMap := (hom f).toLinearMap.rangeRestrict
    isIntertwining' := fun s => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun ((hom f).isIntertwining' s) x) }
  have hp := he.surjective_map p hX (LinearMap.surjective_rangeRestrict _)
  have hi := he.injective_map (imageι f) hY (subtype_injective _ _)
  have hI := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective
    (imageι f) (subtype_injective _ _) hY
  obtain ⟨S, hS, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hI
  have hq' := he.surjective_map q hI hq
  have := hs S hS
  obtain ⟨s, hs0⟩ := exists_ne (0 : F.obj S)
  obtain ⟨x, rfl⟩ := hq' s
  obtain ⟨y, rfl⟩ := hp x
  intro hz
  have hfy : hom (F.map (imageι f)) (hom (F.map p) y) = 0 := by
    change hom (F.map p ≫ F.map (imageι f)) y = 0
    rw [← F.map_comp, show p ≫ imageι f = f from rfl, hz]
    rfl
  have hpy := hi (hfy.trans (map_zero _).symm)
  exact hs0 (by rw [hpy, map_zero])

/-- Faithfulness on the full finite-length subcategory. -/
theorem faithful [F.Additive] (hF : PreservesFiniteLength F)
    (hs : ∀ S, S.IsIrreducible → (F.obj S).IsIrreducible) :
    (finiteLengthAction F hF).Faithful where
  map_injective {X Y} f g e := by
    apply ObjectProperty.hom_ext
    apply sub_eq_zero.mp
    by_contra h
    apply he.map_ne_zero (fun S hS => by
      have := hs S hS
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) (F.obj S).representation.asModule)
      (f.hom - g.hom) X.property Y.property h
    rw [F.map_sub, sub_eq_zero]
    exact congrArg (fun k => k.hom) e

end PreservesFiniteLengthShortExact
end Langlands.SmoothRep
