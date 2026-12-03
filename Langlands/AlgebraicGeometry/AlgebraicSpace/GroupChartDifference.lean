import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothRelationQuotientStatement
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! # The difference map from a chart of a group presheaf -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}}

local notation "F" => G ⋙ forget GrpCat

private theorem map_chart_app {T W : (Over S)ᵒᵖ} (f : T ⟶ W) {U : Over S}
    (a : (schemeYoneda S).obj U ⟶ F) (k : T.unop ⟶ U) :
    G.map f (a.app T ⟨k⟩) = a.app W ⟨f.unop ≫ k⟩ :=
  (a.naturality_apply f ⟨k⟩).symm

/-- The quotient of the two evaluations of a chart in a presheaf of groups. -/
def chartDifference {U : Over S} (a : (schemeYoneda S).obj U ⟶ F) : (schemeYoneda S).obj (U ⊗ U) ⟶ F where
  app T := ↾fun k ↦ a.app T ⟨k.down ≫ fst U U⟩ / a.app T ⟨k.down ≫ snd U U⟩
  naturality {T W} f := by
    ext ⟨k⟩
    change a.app W ⟨(f.unop ≫ k) ≫ fst U U⟩ / a.app W ⟨(f.unop ≫ k) ≫ snd U U⟩ =
      G.map f (a.app T ⟨k ≫ fst U U⟩ / a.app T ⟨k ≫ snd U U⟩)
    rw [map_div, map_chart_app, map_chart_app, Category.assoc, Category.assoc]

@[simp]
theorem chartDifference_app {T U : Over S} (a : (schemeYoneda S).obj U ⟶ F) (k : T ⟶ U ⊗ U) :
    (chartDifference a).app (op T) ⟨k⟩ =
      a.app (op T) ⟨k ≫ fst U U⟩ / a.app (op T) ⟨k ≫ snd U U⟩ :=
  rfl

/-- Multiplication of a test map by a chart point, as a map from the product. -/
private def translateChart {T U : Over S} (g : (schemeYoneda S).obj T ⟶ F) (a : (schemeYoneda S).obj U ⟶ F) :
    (schemeYoneda S).obj (T ⊗ U) ⟶ F where
  app W := ↾fun k ↦ g.app W ⟨k.down ≫ fst T U⟩ * a.app W ⟨k.down ≫ snd T U⟩
  naturality {W Z} f := by
    ext ⟨k⟩
    change g.app Z ⟨(f.unop ≫ k) ≫ fst T U⟩ * a.app Z ⟨(f.unop ≫ k) ≫ snd T U⟩ =
      G.map f (g.app W ⟨k ≫ fst T U⟩ * a.app W ⟨k ≫ snd T U⟩)
    rw [map_mul, map_chart_app, map_chart_app, Category.assoc, Category.assoc]

/-- A base change of the difference map is obtained by pulling the chart back
along the translated test map and then projecting to the test scheme. -/
private theorem isPullback_chartDifference {T U P : Over S}
    (g : (schemeYoneda S).obj T ⟶ F) (a : (schemeYoneda S).obj U ⟶ F)
    (l : P ⟶ U) (r : P ⟶ T ⊗ U)
    (sq : IsPullback ((schemeYoneda S).map l) ((schemeYoneda S).map r) a (translateChart g a)) :
    IsPullback ((schemeYoneda S).map (lift l (r ≫ snd T U))) ((schemeYoneda S).map (r ≫ fst T U))
      (chartDifference a) g := by
  refine IsPullback.of_forall_isPullback_app fun W => ?_
  rw [Types.isPullback_iff]
  have comm (k : W.unop ⟶ P) :
      a.app W ⟨k ≫ l⟩ = g.app W ⟨(k ≫ r) ≫ fst T U⟩ *
        a.app W ⟨(k ≫ r) ≫ snd T U⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w W) ⟨k⟩
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨k⟩
    change a.app W ⟨k ≫ lift l (r ≫ snd T U) ≫ fst U U⟩ /
        a.app W ⟨k ≫ lift l (r ≫ snd T U) ≫ snd U U⟩ =
      g.app W ⟨k ≫ r ≫ fst T U⟩
    simp only [lift_fst, lift_snd]
    rw [comm k, Category.assoc, Category.assoc, mul_div_cancel_right]
  · rintro ⟨k⟩ ⟨k'⟩ ⟨h₁, h₂⟩
    have a₁ : k ≫ lift l (r ≫ snd T U) = k' ≫ lift l (r ≫ snd T U) :=
      congrArg ULift.down h₁
    have a₂ : k ≫ r ≫ fst T U = k' ≫ r ≫ fst T U := congrArg ULift.down h₂
    apply Types.ext_of_isPullback (sq.app W)
    · apply ULift.ext
      change k ≫ l = k' ≫ l
      simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst U U) a₁
    · apply ULift.ext
      change k ≫ r = k' ≫ r
      apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc] using a₂
      · simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd U U) a₁
  · rintro ⟨k⟩ ⟨j⟩ hj
    have he : a.app W ⟨k ≫ fst U U⟩ / a.app W ⟨k ≫ snd U U⟩ = g.app W ⟨j⟩ := hj
    let m := lift j (k ≫ snd U U)
    have hm : a.app W ⟨k ≫ fst U U⟩ = (translateChart g a).app W ⟨m⟩ := by
      change a.app W ⟨k ≫ fst U U⟩ = g.app W ⟨m ≫ fst T U⟩ *
        a.app W ⟨m ≫ snd T U⟩
      simpa only [m, lift_fst, lift_snd] using (div_eq_iff_eq_mul.mp he)
    obtain ⟨⟨v⟩, hv₁, hv₂⟩ := Types.exists_of_isPullback (sq.app W)
      ⟨k ≫ fst U U⟩ ⟨m⟩ hm
    have hl : v ≫ l = k ≫ fst U U := congrArg ULift.down hv₁
    have hr : v ≫ r = m := congrArg ULift.down hv₂
    refine ⟨⟨v⟩, ?_, ?_⟩
    · apply ULift.ext
      change v ≫ lift l (r ≫ snd T U) = k
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, hl]
      · rw [Category.assoc, lift_snd, ← Category.assoc, hr, lift_snd]
    · apply ULift.ext
      change v ≫ r ≫ fst T U = j
      rw [← Category.assoc, hr, lift_fst]

/-- The difference map of an étale chart smooth over the base is representably
smooth. -/
theorem isSmooth_chartDifference {U : Over S} (a : (schemeYoneda S).obj U ⟶ F)
    (ha : IsEtale a) [Smooth U.hom] : IsSmooth (chartDifference a) := by
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let := MorphismProperty.RespectsIso.inverseImage (@Smooth.{u}) (Over.forget S)
  apply MorphismProperty.relative.of_exists
  intro T g
  let b := translateChart g a
  let l := Functor.relativelyRepresentable.fst' ha.representable b
  let r := ha.rep.snd b
  have sq := Functor.relativelyRepresentable.isPullback' ha.representable b
  have : Etale r.left := ha.projection b ((schemeYoneda S).map l) r sq
  have : Smooth (fst T U).left :=
    inferInstanceAs (Smooth (pullback.fst T.hom U.hom))
  exact ⟨_, (schemeYoneda S).map (lift l (r ≫ snd T U)), r ≫ fst T U,
    isPullback_chartDifference g a l r sq,
    inferInstanceAs (Smooth (r.left ≫ (fst T U).left))⟩

end Langlands.AlgebraicGeometry.AlgebraicSpace
