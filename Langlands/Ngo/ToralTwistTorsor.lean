import Langlands.Ngo.ToralTwistWeyl

/-! # Cameral lifts and the twisted Weyl torsor on the regular open -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I]

namespace ToralTwist

variable (A : ToralTwist f ρ a) {T U : Over S}

/-- Sections of the cameral cover determined by a point of the quotient. -/
abbrev Lifts (c : T ⟶ A.base.bundle) := {x : T ⟶ A.space.bundle // x ≫ A.cover = c}

/-- Restrict a lift along a morphism of tests. -/
def pullLift {c : T ⟶ A.base.bundle} (g : U ⟶ T) (x : A.Lifts c) : A.Lifts (g ≫ c) :=
  ⟨g ≫ x.val, by rw [Category.assoc, x.property]⟩

lemma regular_comp {c : T ⟶ A.base.bundle} (hc : c.left ⁻¹ᵁ A.regular = ⊤) (g : U ⟶ T) :
    (g ≫ c).left ⁻¹ᵁ A.regular = ⊤ := by
  change (g.left ≫ c.left) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, hc, Scheme.Hom.preimage_top]

open Limits in
set_option backward.isDefEq.respectTransparency false in
/-- A regular section lifts after a finite étale surjective base change. -/
theorem locally_lifts [IsFinite A.cover.left] [Surjective A.cover.left]
    [Etale (A.cover.left ∣_ A.regular)] (c : T ⟶ A.base.bundle)
    (hc : c.left ⁻¹ᵁ A.regular = ⊤) :
    ∃ (U : Over S) (g : U ⟶ T), IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Nonempty (A.Lifts (g ≫ c)) := by
  have h : Set.range c.left ⊆ Set.range A.regular.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ c.left ⁻¹ᵁ A.regular
    rw [hc]
    trivial
  let q := IsOpenImmersion.lift A.regular.ι c.left h
  let p := A.cover.left ∣_ A.regular
  have hf : IsFinite p := MorphismProperty.of_isPullback
    (P := @IsFinite) (isPullback_morphismRestrict ..).flip inferInstance
  have hs : Surjective p := MorphismProperty.of_isPullback
    (P := @Surjective) (isPullback_morphismRestrict ..).flip inferInstance
  let g := pullback.fst q p
  let x := pullback.snd q p ≫ (A.cover.left ⁻¹ᵁ A.regular).ι
  have he : x ≫ A.cover.left = g ≫ c.left := by
    unfold x g
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, ← pullback.condition,
      Category.assoc, IsOpenImmersion.lift_fac]
  have hx : x ≫ A.space.bundle.hom = g ≫ T.hom := by
    rw [← Over.w A.cover, ← Category.assoc, he, Category.assoc, Over.w]
  refine ⟨Over.mk (g ≫ T.hom), Over.homMk g rfl, ?_, ?_, ?_,
    ⟨⟨Over.homMk x hx, Over.OverMorphism.ext he⟩⟩⟩
  · exact inferInstanceAs (IsFinite (pullback.fst q p))
  · exact inferInstanceAs (Etale (pullback.fst q p))
  · exact inferInstanceAs (Surjective (pullback.fst q p))

variable {A} (W : A.Weyl)

namespace Weyl

/-- On every test, two lifts of the same regular point differ by a unique section
of the twisted Weyl group. -/
def SimplyTransitive : Prop :=
  ∀ {T : Over S} (x y : T ⟶ A.space.bundle), (x ≫ A.cover).left ⁻¹ᵁ A.regular = ⊤ →
    x ≫ A.cover = y ≫ A.cover → ∃! w : T ⟶ W.group.X, W.action.act w x = y

variable {W} (h : W.SimplyTransitive) {c : T ⟶ A.base.bundle} (hc : c.left ⁻¹ᵁ A.regular = ⊤)

/-- The division map sends `(x,y)` to the element taking `x` to `y`. -/
def division (x y : A.Lifts c) : T ⟶ W.group.X :=
  (h x.val y.val (by rw [x.property]; exact hc) (x.property.trans y.property.symm)).choose

include h hc in
theorem division_act (x y : A.Lifts c) :
    W.action.act (division h hc x y) x.val = y.val :=
  (h x.val y.val (by rw [x.property]; exact hc) (x.property.trans y.property.symm)).choose_spec.1

include h hc in
theorem division_eq (x y : A.Lifts c) {w : T ⟶ W.group.X} (hw : W.action.act w x.val = y.val) :
    division h hc x y = w :=
  ((h x.val y.val (by rw [x.property]; exact hc)
    (x.property.trans y.property.symm)).choose_spec.2 w hw).symm

/-- Translation from a chosen lift trivializes the torsor of lifts. -/
def orbitEquiv (x : A.Lifts c) : (T ⟶ W.group.X) ≃ A.Lifts c where
  toFun w := ⟨W.action.act w x.val, (W.act_cover w x.val).trans x.property⟩
  invFun := division h hc x
  left_inv _ := division_eq h hc _ _ rfl
  right_inv y := Subtype.ext (division_act h hc x y)

include h hc in
theorem division_mul (x y z : A.Lifts c) :
    division h hc x z = division h hc y z * division h hc x y := by
  apply division_eq
  rw [SchemeAction.act_mul, division_act, division_act]

include h hc in
theorem division_naturality (g : U ⟶ T) (x y : A.Lifts c) :
    division h (A.regular_comp hc g) (A.pullLift g x) (A.pullLift g y) =
      g ≫ division h hc x y := by
  apply division_eq
  change W.action.act _ (g ≫ x.val) = g ≫ y.val
  rw [← SchemeAction.naturality, division_act]

end Weyl
end ToralTwist

/-- Simple transitivity on the regular open of the twisted quotient. -/
def ToralTwistTorsorStatement : Prop :=
  ∀ (k : Type u) [Field k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (P : RootDatum I X Y) [P.IsReduced] (b : P.Base),
    GoodCharacteristic k b → ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {D : Type v} [Group D] (ρ : EtaleRightTorsor S D) (a : D →* P.Aut) (A : ToralTwist f ρ a)
      (W : A.Weyl), W.SimplyTransitive

end Langlands.Ngo
