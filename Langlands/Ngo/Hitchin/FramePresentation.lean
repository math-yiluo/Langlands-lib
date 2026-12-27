import Langlands.Ngo.Hitchin.FramedDescentLifts
import Langlands.Ngo.Hitchin.FramedDescent
import Langlands.AlgebraicGeometry.Stacks.SchemeAtlas
import Langlands.GroupScheme.IntegralTorsorPoint

/-! # Fibres of a presentation by a universal framed torsor -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor.ArrowDescent
open Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda)
open Langlands.CategoryTheory.PseudofunctorPointFiber (Points pullIso)

namespace Langlands.Ngo.Hitchin.MarkedTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {B S : Scheme.{u}} (D : MarkedTests B S) {U T W V : Over B}
  (P : D.Framed U) (Q : D.Under T)

/-- Universality on classes together with the absence of framed automorphisms. -/
structure Universal : Prop where
  thin : D.Thin
  classifies : ∀ {Y : Over B} (R : D.Framed Y),
    ∃! t : Y ⟶ U, Nonempty (D.restrict t P ⟶ R)

/-- The test scheme of frames is the total space of the torsor pulled back to the mark. -/
abbrev frameSpace : Over T.left := (Over.pullback (D.m T)).obj (tor Q).X

/-- Transport of the universal frame along the isomorphism in a point fibre. -/
def transport (Z : Over T) (c : Points D.F (D.forget P) Q Z) :
    Over.mk (D.m Z.left) ⟶ (tor (D.pull Z.hom Q)).X :=
  (D.restrict c.1 P).frame ≫ (lower c.2.hom).iso.hom

theorem transport_bijective (h : D.Universal P) (Z : Over T) :
    Function.Bijective (D.transport P Q Z) := by
  constructor
  · rintro ⟨a, e⟩ ⟨b, f⟩ he
    let R : D.Framed Z.left := ⟨tor (D.pull Z.hom Q), D.transport P Q Z ⟨b, f⟩⟩
    have ea : D.Preserves (D.restrict a P) R e.hom := he
    have fb : D.Preserves (D.restrict b P) R f.hom := rfl
    have hab := (h.classifies R).unique (y₁ := a) (y₂ := b)
      ⟨⟨lower e.hom, ea⟩⟩ ⟨⟨lower f.hom, fb⟩⟩
    subst b
    have ef : e = f := Iso.ext (D.unique h.thin ea fb)
    subst f
    rfl
  · intro s
    let R : D.Framed Z.left := ⟨tor (D.pull Z.hom Q), s⟩
    obtain ⟨a, ⟨e⟩, _⟩ := h.classifies R
    let i : D.forget (D.restrict a P) ≅ D.pull Z.hom Q :=
      { hom := D.lift e
        inv := D.lift (Groupoid.inv e)
        hom_inv_id := congrArg (fun w => D.lift w) (Groupoid.comp_inv e)
        inv_hom_id := congrArg (fun w => D.lift w) (Groupoid.inv_comp e) }
    exact ⟨⟨a, i⟩, e.comm⟩

/-- The point in the scheme of frames given by a point of the stack fibre. -/
def eval (Z : Over T.left) (c : PointFiberPoints D.F (D.forget P) Q Z) :
    Z ⟶ D.frameSpace Q :=
  let t := (T.iteratedSliceBackward.obj Z).hom
  Over.homMk (pullback.lift (D.localFrame t (D.restrict c.1 P) Q c.2.hom) Z.hom
    (D.localFrame_over t (D.restrict c.1 P) Q c.2.hom)) (pullback.lift_snd _ _ _)

theorem eval_bijective (h : D.Universal P) (Z : Over T.left) :
    Function.Bijective (D.eval P Q Z) := by
  let V := T.iteratedSliceBackward.obj Z
  let t := V.hom
  let M := Over.mk (D.m V.left)
  let e := (tor Q).pullbackPointsEquiv (D.L.map t).left M
  let f := (Over.mapPullbackAdj (D.m T)).homEquiv Z (tor Q).X
  let i : (Over.map (D.L.map t).left).obj M ≅ (Over.map (D.m T)).obj Z :=
    Over.isoMk (Iso.refl _) (by simp only [Iso.refl_hom, Category.id_comp]; exact D.natural t)
  let r := e.trans ((Iso.homCongr i (Iso.refl (tor Q).X)).trans f)
  have eq : D.eval P Q Z = r ∘ D.transport P Q V := by
    funext c
    let y := (Iso.homCongr i (Iso.refl (tor Q).X)) (e (D.transport P Q V c))
    change D.eval P Q Z c = f y
    apply f.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    change (D.eval P Q Z c).left ≫ pullback.fst (tor Q).X.hom (D.m T) = y.left
    simp only [eval, Over.homMk_left, pullback.lift_fst]
    change _ = 𝟙 _ ≫ (((D.restrict c.1 P).frame.left ≫ und c.2.hom) ≫
      pr (D.L.map t) Q) ≫ 𝟙 _
    simp [localFrame, t, V]
  rw [eq]
  exact r.bijective.comp (D.transport_bijective P Q h V)

theorem eval_natural {Z Z' : Over T.left} (v : Z' ⟶ Z)
    (c : PointFiberPoints D.F (D.forget P) Q Z) :
    D.eval P Q Z' ((pointFiberPresheaf D.F (D.forget P) Q).map v.op c) =
      v ≫ D.eval P Q Z c := by
  let g := (T.iteratedSliceBackward.map v).left
  let a := (T.iteratedSliceBackward.obj Z).hom
  let r := (T.iteratedSliceBackward.obj Z').hom
  have w : g ≫ a = r := (T.iteratedSliceBackward.map v).w
  let e := (D.F.map g.op.toLoc).toFunctor.map c.2.hom ≫
    FppfTorsor.ArrowDescent.compare D.F g a r w Q
  have h := D.localFrame_comp r (P := D.restrict (g ≫ c.1) P) (Q := D.restrict g (D.restrict c.1 P))
    Q (D.preserves_compare_symm g c.1 (g ≫ c.1) rfl P) e
  have he := h.trans (D.localFrame_natural g a r w (D.restrict c.1 P) Q c.2.hom)
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [eval, Over.homMk_left, Over.comp_left, Category.assoc, pullback.lift_fst]
    exact he
  · exact (Over.w _).trans (Over.w (v ≫ D.eval P Q Z c)).symm

/-- The full point fibre, including its isomorphism datum, is represented
by the torsor of choices of a frame at the mark. -/
def frameSpaceIso (h : D.Universal P) :
    (schemeYoneda T.left).obj (D.frameSpace Q) ≅ pointFiberPresheaf D.F (D.forget P) Q :=
  Iso.symm (NatIso.ofComponents
    (fun Z => ((Equiv.ofBijective _ (D.eval_bijective P Q h Z.unop)).trans
      Equiv.ulift.symm).toIso) (by
      intro Z W v
      apply ConcreteCategory.hom_ext
      intro c
      exact congrArg ULift.up (D.eval_natural P Q v.unop c)))

/-- A universal framed object presents the whole unframed groupoid
by a smooth surjection when the group is smooth affine. -/
theorem presentation [Smooth D.G.X.hom] [IsAffineHom D.G.X.hom] (h : D.Universal P) :
    IsSmoothSurjectivePresentation D.F (D.forget P) := by
  intro T R
  let H := (GroupScheme.baseChange (D.L.obj T).hom).obj D.G
  have : Smooth H.X.hom :=
    inferInstanceAs (Smooth (pullback.snd D.G.X.hom (D.L.obj T).hom))
  have : IsAffineHom H.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom D.G.X.hom›
  let A : FppfTorsor H := tor R
  have : IsAffineHom A.X.hom := A.affine
  have : Smooth A.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul H A.X A.flat
    A.surjective inferInstance A.isIso_leftSMul
  have := A.surjective
  exact ⟨D.frameSpace R, ⟨D.frameSpaceIso P R h⟩,
    inferInstanceAs (Smooth (pullback.snd A.X.hom (D.m T))),
    inferInstanceAs (Surjective (pullback.snd A.X.hom (D.m T)))⟩

end Langlands.Ngo.Hitchin.MarkedTests

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {C : Over X.left}
  {J : CommGroupScheme C.left} {a : Parameter X C A} {x : A ⟶ X}
  (R : RigidifiedRepresentation X J a x)

local notation "D" => markedParameterTests X J a x

/-- The classifying point of each framed torsor is the unique parameter
over which the universal object becomes isomorphic to that torsor. -/
theorem universal_framed : (D).Universal R.universal := by
  refine ⟨R.thin, ?_⟩
  intro Y L
  refine ⟨R.point L, ⟨(R.universal_property L).some.default⟩, ?_⟩
  intro t ht
  have hh : IsIsomorphic ((rigidifiedRestrict X J a x t).obj R.universal) L :=
    Groupoid.isIsomorphic_iff_nonempty_hom.mpr ht
  have h := (R.point_eq_iff _ _).mpr hh
  rwa [point_natural, point_universal, Category.comp_id] at h

/-- Forgetting the frame of the universal family gives a scheme
presentation of the unframed Picard stack over the parameter base. -/
theorem presentation [Smooth J.X.hom] [IsAffineHom J.X.hom] :
    IsSmoothSurjectivePresentation (parameterStack X J a) ((D).forget R.universal) := by
  have : Smooth (D).G.X.hom := ‹Smooth J.X.hom›
  have : IsAffineHom (D).G.X.hom := ‹IsAffineHom J.X.hom›
  exact (D).presentation R.universal R.universal_framed

include R in
theorem parameterAtlas [Smooth J.X.hom] [IsAffineHom J.X.hom] :
    HasLocallyFiniteTypeSmoothSchemeAtlas (parameterStack X J a) :=
  ⟨R.group.X, (D).forget R.universal, inferInstance, R.presentation⟩

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
