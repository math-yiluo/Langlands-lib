import Langlands.AlgebraicGeometry.Stacks.Morphism

/-! # The scheme fibres of a fibrewise equivalence -/

universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks

variable {S : Scheme.{u}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  (α : Pseudofunctor.StrongTrans F G) {T : Over S} (η : G.obj (.mk (op T)))

/-- Fullness on fibres implies fullness of the induced functor of total categories. -/
lemma full_total_of_full (h : ∀ U : Over S, (α.app (.mk (op U))).toFunctor.Full) :
    (Pseudofunctor.CoGrothendieck.map α).Full where
  map_surjective {x y} f := by
    let A := (α.app (.mk (op x.base))).toFunctor
    let : A.Full := h _
    refine ⟨⟨f.base, A.preimage (f.fiber ≫
      (α.naturality f.base.op.toLoc).inv.toNatTrans.app y.fiber)⟩, ?_⟩
    refine Hom.ext _ _ ?_ ?_
    · rfl
    simp [A, ← Cat.Hom₂.comp_app]

namespace FramedObject

/-- A point in the preimage of the pullback supplies a framing. -/
def ofEssSurj (h : ∀ U : Over S, (α.app (.mk (op U))).toFunctor.EssSurj)
    (Z : Over T) : FramedObject α η Z :=
  let A := (α.app (.mk (op Z.left))).toFunctor
  letI : A.EssSurj := h _
  let y := (G.map Z.hom.op.toLoc).toFunctor.obj η
  ⟨A.objPreimage y, ⟨Z.hom, (A.objObjPreimageIso y).hom⟩, rfl⟩

variable [∀ U : Over S, IsGroupoid (G.obj (.mk (op U)))]

/-- Two arrows to a fixed point above the same base map differ by a vertical arrow. -/
lemma factor_vertical {U : Over S} {a b : G.obj (.mk (op U))}
    (f : (⟨U, a⟩ : ∫ᶜ G) ⟶ ⟨T, η⟩) (g : (⟨U, b⟩ : ∫ᶜ G) ⟶ ⟨T, η⟩)
    (e : f.base = g.base) :
    ∃ k : (⟨U, a⟩ : ∫ᶜ G) ⟶ ⟨U, b⟩, k.base = 𝟙 U ∧ k ≫ g = f := by
  obtain ⟨p, f⟩ := f
  obtain ⟨q, g⟩ := g
  change p = q at e
  subst q
  let d := (G.map (𝟙 U).op.toLoc).toFunctor.map g ≫
    (G.mapComp p.op.toLoc (𝟙 U).op.toLoc).inv.toNatTrans.app η
  refine ⟨⟨𝟙 U, f ≫ eqToHom (by simp) ≫ inv d⟩, rfl, ?_⟩
  apply Hom.ext _ _ (Category.id_comp p)
  simp [d]

variable {α η}

lemma related_of_full (h : ∀ U : Over S, (α.app (.mk (op U))).toFunctor.Full)
    {Z : Over T} (x y : FramedObject α η Z) : Related x y := by
  obtain ⟨k, hk, he⟩ := factor_vertical η x.arrow y.arrow (x.over.trans y.over.symm)
  have := full_total_of_full α h
  obtain ⟨l, hl⟩ := (Pseudofunctor.CoGrothendieck.map α).map_surjective
    (X := x.source) (Y := y.source) k
  refine ⟨l, ?_, by rw [hl, he]⟩
  exact (congrArg Hom.base hl).trans hk

end FramedObject

variable [∀ U : Over S, IsGroupoid (G.obj (.mk (op U)))]

lemma morphismFiber_subsingleton_of_full
    (h : ∀ U : Over S, (α.app (.mk (op U))).toFunctor.Full) (Z : (Over T.left)ᵒᵖ) :
    Subsingleton ((morphismFiber α η).obj Z) := by
  constructor
  intro a b
  exact Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.sound (FramedObject.related_of_full h x y)

/-- A fibrewise equivalence has the identity scheme as its fibre over every point. -/
def morphismFiberIsoOfEquivalence
    (h : ∀ U : Over S, (α.app (.mk (op U))).toFunctor.IsEquivalence) :
    (AlgebraicSpace.schemeYoneda T.left).obj (Over.mk (𝟙 T.left)) ≅ morphismFiber α η := by
  have hs := morphismFiber_subsingleton_of_full α η (fun U => (h U).full)
  refine NatIso.ofComponents (fun Z => Equiv.toIso ?_) ?_
  · exact {
      toFun := fun _ => Quot.mk _
        (FramedObject.ofEssSurj α η (fun U => (h U).essSurj) (T.iteratedSliceBackward.obj Z.unop))
      invFun := fun _ => ⟨Over.mkIdTerminal.from Z.unop⟩
      left_inv := fun _ => ULift.ext (Over.mkIdTerminal.hom_ext _ _)
      right_inv := fun _ => (hs Z).elim _ _ }
  · intro Z W f
    apply ConcreteCategory.hom_ext
    exact fun _ => (hs W).elim _ _

lemma representableBySchemes_of_equivalence
    (h : ∀ U : Over S, (α.app (.mk (op U))).toFunctor.IsEquivalence) :
    RepresentableBySchemes α :=
  ⟨fun U => (h U).faithful, fun _ x => ⟨_, ⟨morphismFiberIsoOfEquivalence α x h⟩⟩⟩

lemma hasRepresentableProperty_of_equivalence
    (h : ∀ U : Over S, (α.app (.mk (op U))).toFunctor.IsEquivalence)
    (P : MorphismProperty Scheme.{u}) (hP : ∀ X, P (𝟙 X)) :
    HasRepresentableProperty α P :=
  ⟨fun U => (h U).faithful, fun U x =>
    ⟨(AlgebraicSpace.schemeToSpace U.left).obj (Over.mk (𝟙 U.left)),
      ⟨morphismFiberIsoOfEquivalence α x h⟩,
      AlgebraicSpace.HasAtlasProperty.of_scheme _ (hP _)⟩⟩

end Langlands.AlgebraicGeometry.Stacks
