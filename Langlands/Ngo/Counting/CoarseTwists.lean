import Langlands.CategoryTheory.FixedGroupoidMass
import Langlands.Ngo.Counting.TwistedPoint

/-! # From fixed objects in a transporter groupoid to coarse twists -/

open CategoryTheory CategoryTheory.Endofunctor Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v t r w

variable {P : Type u} [Group P] {M : Type v} [MulAction P M]
  (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)

/-- Frobenius on the action groupoid acts on the points and on the labels. -/
def actionFrobenius : ActionCategory P M ⥤ ActionCategory P M where
  obj x := ActionCategory.objEquiv P _ (τ x.back)
  map {x y} f := ⟨σ f.hom, by
    change σ f.hom • τ x.back = τ y.back
    rw [← he, show (f.hom : P) • x.back = y.back from f.map_val]⟩
  map_id _ := Functor.Elements.hom_ext (map_one σ)
  map_comp f g := Functor.Elements.hom_ext (map_mul σ g.hom f.hom)

/-- Read a fixed structure as the pair of a point and its twist. -/
def readTwist :
    IsoAlgebra (actionFrobenius σ τ he) ⥤ TwistedGroupoid σ τ he where
  obj x := ActionCategory.objEquiv P _ ⟨x.carrier.back, x.obj.str.hom, x.obj.str.map_val⟩
  map {x y} f := ⟨f.hom.f.hom, by
    refine TwistedPoint.ext f.hom.f.map_val ?_
    have h : (y.obj.str.hom : P) * σ f.hom.f.hom = f.hom.f.hom * x.obj.str.hom :=
      congrArg (fun g => g.hom) f.hom.h
    exact (mul_inv_eq_iff_eq_mul.mpr h.symm)⟩
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

/-- Geometric fixed objects retain all inner arrows. A projection which
lifts all transporters and has finite inertia preserves the mass. -/
def CoarseTwistsStatement : Prop :=
  ∀ (P : Type u) [Group P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m),
    (readTwist σ τ he).IsEquivalence ∧
    ∀ (C : Type t) [Category.{r} C] [IsGroupoid C]
      (π : C ⥤ ActionCategory P M) [π.Full] [π.EssSurj],
      (∀ x, Finite (InertiaKernel π x)) →
      ∀ (F : C ⥤ C) (e : π ⋙ actionFrobenius σ τ he ≅ F ⋙ π)
        (h : IsFinite (TwistedGroupoid σ τ he)),
        ∃ h' : IsFinite (IsoAlgebra F), ∀ (K : Type w) [Field K] [CharZero K]
          (a : Weight (TwistedGroupoid σ τ he) K),
          weightedCard h' (a.pullback (IsoAlgebra.mapOfNatIso e ⋙ readTwist σ τ he)) =
            weightedCard h a

end Langlands.Ngo.Counting
