import Langlands.GroupScheme.SectionTorsorTwistMap
import Langlands.GroupScheme.SectionTorsorTwistReduction

/-! # Canonical maps between balanced products -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange BalancedAction
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
  [b : ModObj G.X Z] {χ : Z ⟶ C} {ε : C ⟶ Z}
  {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
  {c : T ⟶ C}
  {Q Q' : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
  {A A' : QuotientObject.Fiber G Z T}

theorem sectionOperator_congr {V : Over T.left}
    {x y : (Over.map T.hom).obj V ⟶ Z} (e : x = y)
    (hx : x ≫ χ = basePoint V ≫ c) (hy : y ≫ χ = basePoint V ≫ c)
    (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X) :
    sectionOperator b χ ε f c x hx h = sectionOperator b χ ε f c y hy h := by
  subst y
  rfl

namespace SectionTorsorTwist

variable [IsCommMonObj (fibreGroup b ε).X]

theorem presentation (D : SectionTorsorTwist χ ε f c Q A)
    (hf : IsEquivariantExtension b χ ε f) (ha : OverParameter χ (𝟙 Z) c A) :
    ∃ d : SchemeAction ((baseChange c.left).obj (fibreGroup b ε)) A.P.X,
      (∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (t : V ⟶ A.P.X), d.act h t =
          sectionOperator b χ ε f c (point T.hom Z V (t ≫ A.a.hom)) (BalancedAction.parameter ha t) h⁻¹ • t) ∧
      ∀ {V : Over T.left} (h : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X)
        (r : V ⟶ Q.X) (t : V ⟶ A.P.X), lift (h • r) (d.act h t) ≫ D.q = lift r t ≫ D.q := by
  obtain ⟨d, hd, _, _⟩ := exists_action hf ha
  refine ⟨inverseAction d, ?_, ?_⟩
  · intro V h t
    rw [inverseAction_act, hd h⁻¹ t (BalancedAction.parameter ha t)]
  · intro V h r t
    have he := D.balanced h⁻¹ (h • r) t (BalancedAction.parameter ha t)
    rw [inv_smul_smul] at he
    rw [inverseAction_act, hd h⁻¹ t (BalancedAction.parameter ha t), ← he]

end SectionTorsorTwist

theorem sectionTorsorTwistMap : SectionTorsorTwistMapStatement.{u} := by
  intro S G Z C T b χ ε _ f hf c Q Q' A A' ha ha' D E u v
  obtain ⟨d, hd, hi⟩ := D.presentation hf ha
  obtain ⟨e, he, hj⟩ := E.presentation hf ha'
  let H := (baseChange c.left).obj (fibreGroup b ε)
  let X : TwistedTorsor Q A.P := ⟨D.B.P, D.q, hi, D.isIso_pair, D.equivariant⟩
  let Y : TwistedTorsor Q' A'.P := ⟨E.B.P, E.q, hj, E.isIso_pair, E.equivariant⟩
  have hv : TwistedTorsor.Compatible H v.e := by
    intro V h t
    change d.act h t ≫ v.e.iso.hom = e.act h (t ≫ v.e.iso.hom)
    have hv' : point T.hom Z V (t ≫ A.a.hom) =
        point T.hom Z V ((t ≫ v.e.iso.hom) ≫ A'.a.hom) := by rw [v.comm_apply]
    rw [hd, he, v.e.equivariant, sectionOperator_congr (f := f) hv' (BalancedAction.parameter ha t)
      (BalancedAction.parameter ha' (t ≫ v.e.iso.hom))]
  let w : D.B.P ⟶ E.B.P := X.map Y u v.e hv
  have hw {V : Over T.left} (r : V ⟶ Q.X) (t : V ⟶ A.P.X) :
      lift r t ≫ D.q ≫ w.iso.hom = lift (r ≫ u.iso.hom) (t ≫ v.e.iso.hom) ≫ E.q :=
    X.lift_map Y u v.e hv r t
  refine ⟨⟨w, ?_⟩, hw, ?_⟩
  · apply X.isTwist.hom_ext
    intro V r t
    change lift r t ≫ D.q ≫ w.iso.hom ≫ E.B.a.hom = lift r t ≫ D.q ≫ D.B.a.hom
    rw [← Category.assoc D.q, ← Category.assoc, hw, Category.assoc, E.descend, D.descend,
      lift_snd_assoc, lift_snd_assoc, v.comm_apply]
  · intro w' hw'
    apply QuotientObject.Hom.ext
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    apply X.isTwist.hom_ext
    intro V r t
    exact (hw' r t).trans (hw r t).symm

/-- Full groupoid of quotient objects at a specified invariant parameter. -/
abbrev ParameterFiber (G : GroupScheme S) {Z C T : Over S} [ModObj G.X Z]
    (χ : Z ⟶ C) (c : T ⟶ C) :=
  ObjectProperty.FullSubcategory (fun A : QuotientObject.Fiber G Z T =>
    OverParameter χ (𝟙 Z) c A)

namespace SectionTorsorTwist

variable [IsCommMonObj (fibreGroup b ε).X]
  (D : SectionTorsorTwist χ ε f c Q A) (E : SectionTorsorTwist χ ε f c Q' A')
  (hf : IsEquivariantExtension b χ ε f)
  (ha : OverParameter χ (𝟙 Z) c A) (ha' : OverParameter χ (𝟙 Z) c A')

def map (u : Q ⟶ Q') (v : A ⟶ A') : D.B ⟶ E.B :=
  (sectionTorsorTwistMap χ ε f hf c ha ha' D E u v).choose

theorem isMap_map (u : Q ⟶ Q') (v : A ⟶ A') :
    D.IsMap E u v (D.map E hf ha ha' u v) :=
  (sectionTorsorTwistMap χ ε f hf c ha ha' D E u v).choose_spec.1

theorem map_id : D.map D hf ha ha (𝟙 Q) (𝟙 A) = 𝟙 D.B := by
  apply (sectionTorsorTwistMap χ ε f hf c ha ha D D (𝟙 Q) (𝟙 A)).unique
    (D.isMap_map D hf ha ha _ _)
  intro V r t
  change lift r t ≫ D.q ≫ 𝟙 _ = lift (r ≫ 𝟙 _) (t ≫ 𝟙 _) ≫ D.q
  simp

theorem map_comp {Q'' : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
    {A'' : QuotientObject.Fiber G Z T} (F : SectionTorsorTwist χ ε f c Q'' A'')
    (ha'' : OverParameter χ (𝟙 Z) c A'')
    (u : Q ⟶ Q') (v : A ⟶ A') (u' : Q' ⟶ Q'') (v' : A' ⟶ A'') :
    D.map F hf ha ha'' (u ≫ u') (v ≫ v') =
      D.map E hf ha ha' u v ≫ E.map F hf ha' ha'' u' v' := by
  apply (sectionTorsorTwistMap χ ε f hf c ha ha'' D F (u ≫ u') (v ≫ v')).unique
    (D.isMap_map F hf ha ha'' _ _)
  intro V r t
  change lift r t ≫ D.q ≫ (D.map E hf ha ha' u v).e.iso.hom ≫
      (E.map F hf ha' ha'' u' v').e.iso.hom =
    lift (r ≫ u.iso.hom ≫ u'.iso.hom) (t ≫ v.e.iso.hom ≫ v'.e.iso.hom) ≫ F.q
  rw [← Category.assoc D.q, ← Category.assoc, D.isMap_map E hf ha ha' u v,
    Category.assoc, E.isMap_map F hf ha' ha'' u' v', Category.assoc, Category.assoc]

/-- Any choice of balanced products at a parameter extends canonically to
a functor of the two input groupoids. -/
def bifunctor (hf : IsEquivariantExtension b χ ε f)
    (P : ∀ Q (A : ParameterFiber G χ c), SectionTorsorTwist χ ε f c Q A.obj) :
    FppfTorsor ((baseChange c.left).obj (fibreGroup b ε)) × ParameterFiber G χ c ⥤
      ParameterFiber G χ c where
  obj x := ⟨(P x.1 x.2).B, (P x.1 x.2).parameter⟩
  map {x y} g := ObjectProperty.homMk
    ((P x.1 x.2).map (P y.1 y.2) hf x.2.property y.2.property g.1 g.2.hom)
  map_id x := ObjectProperty.hom_ext _ ((P x.1 x.2).map_id hf x.2.property)
  map_comp {x y z} g k := ObjectProperty.hom_ext _
    ((P x.1 x.2).map_comp (P y.1 y.2) hf x.2.property y.2.property (P z.1 z.2) z.2.property
      g.1 g.2.hom k.1 k.2.hom)

end SectionTorsorTwist

end Langlands.GroupScheme.ActionStabilizer
