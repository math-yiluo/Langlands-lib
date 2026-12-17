import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.Hitchin.LineTwistAction
import Langlands.GroupScheme.SectionScaling
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-! # Twisting a family of groups over a moving base

The scalar action on the total space carries each fibre to a possibly
other fibre by a group homomorphism. The twist therefore has a group
law over the twist of the base, in particular for the regular centralizer.
-/

noncomputable section
universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C W W' : Over Y}

/-- The first two compatibility laws of `IsSectionScaling`, expressed in
terms of units of the ring of global sections. -/
structure GroupDilation (J : GroupScheme C.left) (δ : Dilation C)
    (σ : Dilation ((Over.map C.hom).obj J.X)) : Prop where
  overBase : σ.Equivariant δ (basePoint J.X)
  onFiber {W : Over Y} (r : Γ(W.left, ⊤)ˣ) (c : W ⟶ C) :
    ∃ t : (Over.mk c.left ⟶ J.X) →* (Over.mk (δ.act r c).left ⟶ J.X),
      ∀ j, (σ.act r (totalPoint (J := J) c j)).left = (t j).left

namespace GroupDilation

variable {J : GroupScheme C.left} {δ : Dilation C}
  {σ : Dilation ((Over.map C.hom).obj J.X)} (h : GroupDilation J δ σ)
  {D : LineBundle Y} (E : LineTwist σ D) (T : LineTwist δ D)

/-- The twisted total space as a scheme over the twisted base. -/
abbrev space : Over T.bundle.left := Over.mk (Dilation.Equivariant.map h.overBase E T).left

include h in
private theorem transport (c : W ⟶ C) (c' : W' ⟶ C) (f : W' ⟶ W) (r : Γ(W'.left, ⊤)ˣ)
    (hc : c' = δ.act r (f ≫ c)) :
    ∃ t : (Over.mk c.left ⟶ J.X) →* (Over.mk c'.left ⟶ J.X),
      ∀ j, σ.act r (f ≫ totalPoint (J := J) c j) = totalPoint (J := J) c' (t j) := by
  subst c'
  let g : Over.mk (f ≫ c).left ⟶ Over.mk c.left := Over.homMk f.left rfl
  let p : (Over.mk c.left ⟶ J.X) →* (Over.mk (f ≫ c).left ⟶ J.X) :=
    { toFun j := g ≫ j
      map_one' := MonObj.comp_one g
      map_mul' := MonObj.comp_mul g }
  obtain ⟨t, ht⟩ := h.onFiber r (f ≫ c)
  refine ⟨t.comp p, fun j => ?_⟩
  have hj : f ≫ totalPoint (J := J) c j = totalPoint (J := J) (f ≫ c) (p j) := by
    ext1
    rfl
  rw [hj]
  ext1
  exact ht (p j)

variable (Z : Over T.bundle.left)

/-- Fibre coordinates indexed by all frames after all changes of test scheme. -/
abbrev Coordinates (J : GroupScheme C.left) :=
  ∀ (W : Over Y) (a : W ⟶ (Over.map T.bundle.hom).obj Z) (e : LineFrame D W),
    Over.mk (T.chart e (a ≫ basePoint Z)).left ⟶ J.X

include h in
private theorem transition (f : W' ⟶ W) (a : W ⟶ (Over.map T.bundle.hom).obj Z)
    (e : LineFrame D W) (e' : LineFrame D W') :
    ∃ t : (Over.mk (T.chart e (a ≫ basePoint Z)).left ⟶ J.X) →*
          (Over.mk (T.chart e' ((f ≫ a) ≫ basePoint Z)).left ⟶ J.X),
      ∀ j j', σ.act ((e.restrict f).ratio e') (f ≫ totalPoint (J := J) _ j) =
        totalPoint (J := J) _ j' ↔ t j = j' := by
  obtain ⟨t, ht⟩ := h.transport (T.chart e (a ≫ basePoint Z))
    (T.chart e' ((f ≫ a) ≫ basePoint Z)) f ((e.restrict f).ratio e') (by
      rw [T.chart_natural, ← T.chart_change, Category.assoc])
  refine ⟨t, fun j j' => ?_⟩
  rw [ht]
  refine ⟨fun eq => ?_, congrArg (totalPoint (J := J) _)⟩
  ext1
  have eq' := congrArg CommaMorphism.left eq
  exact eq'

/-- Both restriction and change of frame are imposed in one compatibility law. -/
def families : Subgroup (Coordinates T Z J) where
  carrier := {x | ∀ (W W' : Over Y) (f : W' ⟶ W) (a : W ⟶ (Over.map T.bundle.hom).obj Z)
    (e : LineFrame D W) (e' : LineFrame D W'),
    σ.act ((e.restrict f).ratio e') (f ≫ totalPoint (J := J) _ (x W a e)) =
      totalPoint (J := J) _ (x W' (f ≫ a) e')}
  one_mem' := by
    intro W W' f a e e'
    obtain ⟨t, ht⟩ := h.transition T Z f a e e'
    exact (ht _ _).mpr (map_one t)
  mul_mem' := by
    intro x y hx hy W W' f a e e'
    obtain ⟨t, ht⟩ := h.transition T Z f a e e'
    exact (ht _ _).mpr ((map_mul t _ _).trans (congrArg₂ (· * ·)
      ((ht _ _).mp (hx W W' f a e e')) ((ht _ _).mp (hy W W' f a e e'))))
  inv_mem' := by
    intro x hx W W' f a e e'
    obtain ⟨t, ht⟩ := h.transition T Z f a e e'
    exact (ht _ _).mpr ((map_inv t _).trans (congrArg Inv.inv ((ht _ _).mp (hx W W' f a e e'))))

/-- Forget the base of a point in the twisted group family. -/
def total (x : Z ⟶ h.space E T) : (Over.map T.bundle.hom).obj Z ⟶ E.bundle :=
  Over.homMk x.left (by
    change x.left ≫ E.bundle.hom = Z.hom ≫ T.bundle.hom
    rw [← Over.w (Dilation.Equivariant.map h.overBase E T), ← Category.assoc]
    exact congrArg (· ≫ T.bundle.hom) x.w)

theorem total_base (x : Z ⟶ h.space E T) :
    h.total E T Z x ≫ Dilation.Equivariant.map h.overBase E T = basePoint Z := by
  ext1
  exact x.w

/-- Read a twisted point in all frames as points of the corresponding fibres. -/
def toFamily (x : Z ⟶ h.space E T) : h.families T Z := by
  let j : Coordinates T Z J := fun W a e =>
    Over.homMk (E.chart e (a ≫ h.total E T Z x)).left (by
      have hc := Dilation.Equivariant.map_chart h.overBase E T e (a ≫ h.total E T Z x)
      rw [Category.assoc, h.total_base] at hc
      exact congrArg CommaMorphism.left hc.symm)
  have hj (W : Over Y) (a : W ⟶ (Over.map T.bundle.hom).obj Z) (e : LineFrame D W) :
      totalPoint (J := J) _ (j W a e) = E.chart e (a ≫ h.total E T Z x) := by
    ext1
    rfl
  refine ⟨j, ?_⟩
  intro W W' f a e e'
  rw [hj, hj, E.chart_natural, ← E.chart_change, Category.assoc]

private def glue (j : h.families T Z) : TwistedPoint σ D ((Over.map T.bundle.hom).obj Z) where
  coord a e := totalPoint (J := J) _ (j.val _ a e)
  naturality a e f := by
    have hf := j.property _ _ f a e (e.restrict f)
    rwa [LineFrame.ratio_self, σ.act_one] at hf
  changeFrame a e e' := by
    have hf := j.property _ _ (𝟙 _) a e e'
    rw [LineFrame.restrict_id, Category.id_comp, Category.id_comp] at hf
    exact hf.symm

private def assemble (j : h.families T Z) : (Over.map T.bundle.hom).obj Z ⟶ E.bundle :=
  (E.points _).symm (h.glue T Z j)

private theorem chart_assemble (j : h.families T Z) (a : W ⟶ (Over.map T.bundle.hom).obj Z)
    (e : LineFrame D W) :
    E.chart e (a ≫ h.assemble E T Z j) = totalPoint (J := J) _ (j.val W a e) := by
  change (E.points _ (a ≫ _)).coord (𝟙 _) e = _
  rw [E.points_natural, assemble, Equiv.apply_symm_apply]
  change (h.glue T Z j).coord (𝟙 W ≫ a) e = _
  rw [Category.id_comp]
  rfl

private theorem assemble_base (j : h.families T Z) :
    h.assemble E T Z j ≫ Dilation.Equivariant.map h.overBase E T = basePoint Z := by
  apply T.chart_ext
  intro W a e
  rw [← Category.assoc, Dilation.Equivariant.map_chart h.overBase E T e (a ≫ h.assemble E T Z j),
    h.chart_assemble]
  ext1
  exact (j.val W a e).w

/-- The group of compatible families is represented by the twisted total space. -/
def points : (Z ⟶ h.space E T) ≃ h.families T Z where
  toFun := h.toFamily E T Z
  invFun j := Over.homMk (h.assemble E T Z j).left (by
    have he := congrArg CommaMorphism.left (h.assemble_base E T Z j)
    exact he)
  left_inv x := by
    have he : h.assemble E T Z (h.toFamily E T Z x) = h.total E T Z x := by
      apply E.chart_ext
      intro W a e
      rw [h.chart_assemble]
      ext1
      rfl
    ext1
    have he' := congrArg CommaMorphism.left he
    exact he'
  right_inv j := by
    apply Subtype.ext
    funext W a e
    ext1
    have he := congrArg CommaMorphism.left (h.chart_assemble E T Z j a e)
    exact he

variable {Z} {Z' : Over T.bundle.left}

private theorem reindex (c c' : W ⟶ C) (hc : c = c') :
    ∃ t : (Over.mk c.left ⟶ J.X) →* (Over.mk c'.left ⟶ J.X), ∀ j, (t j).left = j.left := by
  subst c'
  exact ⟨MonoidHom.id _, fun _ => rfl⟩

private theorem restrict_at (f : Z' ⟶ Z) (a : W ⟶ (Over.map T.bundle.hom).obj Z')
    (e : LineFrame D W) :
    let b := a ≫ (Over.map T.bundle.hom).map f
    ∃ t : (Over.mk (T.chart e (b ≫ basePoint Z)).left ⟶ J.X) →*
        (Over.mk (T.chart e (a ≫ basePoint Z')).left ⟶ J.X),
      ∀ x : Z ⟶ h.space E T, (h.points E T Z' (f ≫ x)).val W a e =
        t ((h.points E T Z x).val W b e) := by
  intro b
  obtain ⟨t, ht⟩ := reindex (J := J) (T.chart e (b ≫ basePoint Z))
    (T.chart e (a ≫ basePoint Z')) (by unfold b; rw [Category.assoc, map_basePoint])
  refine ⟨t, fun x => ?_⟩
  ext1
  rw [ht]
  change (E.chart e (a ≫ h.total E T Z' (f ≫ x))).left = (E.chart e (b ≫ h.total E T Z x)).left
  have he : h.total E T Z' (f ≫ x) = (Over.map T.bundle.hom).map f ≫ h.total E T Z x := by
    ext1
    rfl
  unfold b
  rw [he, Category.assoc]

/-- Restriction by precomposition on the represented functor. -/
def restrict (f : Z' ⟶ Z) : h.families T Z →* h.families T Z' where
  toFun j := h.points E T Z' (f ≫ (h.points E T Z).symm j)
  map_one' := by
    apply Subtype.ext
    funext W a e
    obtain ⟨t, ht⟩ := h.restrict_at E T f a e
    rw [ht, Equiv.apply_symm_apply]
    exact map_one t
  map_mul' x y := by
    apply Subtype.ext
    funext W a e
    obtain ⟨t, ht⟩ := h.restrict_at E T f a e
    change _ = ((h.points E T Z' (f ≫ (h.points E T Z).symm x)).val W a e) *
      ((h.points E T Z' (f ≫ (h.points E T Z).symm y)).val W a e)
    rw [ht, ht, ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact map_mul t _ _

theorem restrict_points (f : Z' ⟶ Z) (x : Z ⟶ h.space E T) :
    h.restrict E T f (h.points E T Z x) = h.points E T Z' (f ≫ x) := by
  change h.points E T Z' (f ≫ (h.points E T Z).symm _) = _
  rw [Equiv.symm_apply_apply]

/-- The functor of groups of compatible coordinates on the twisted base. -/
def functor : (Over T.bundle.left)ᵒᵖ ⥤ GrpCat.{u+1} where
  obj Z := GrpCat.of (h.families T Z.unop)
  map f := GrpCat.ofHom (h.restrict E T f.unop)
  map_id Z := by
    apply ConcreteCategory.hom_ext
    intro j
    obtain ⟨x, rfl⟩ := (h.points E T Z.unop).surjective j
    change h.restrict E T (𝟙 _) _ = h.points E T _ x
    rw [h.restrict_points, Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro j
    obtain ⟨x, rfl⟩ := (h.points E T _).surjective j
    change h.restrict E T (g.unop ≫ f.unop) _ = h.restrict E T g.unop (h.restrict E T f.unop _)
    rw [h.restrict_points, h.restrict_points, h.restrict_points, Category.assoc]

/-- The representation used to transport the group law. -/
def representation : (h.functor E T ⋙ forget GrpCat).RepresentableBy (h.space E T) where
  homEquiv := h.points E T _
  homEquiv_comp f x := (h.restrict_points E T f x).symm

/-- The twist with its fibrewise group law. -/
def group : GroupScheme T.bundle.left :=
  letI := GrpObj.ofRepresentableBy (h.space E T) (h.functor E T) (h.representation E T)
  ⟨h.space E T⟩

variable (Z)

/-- Group law on points, computed in the product of the fibre groups. -/
def pointsMulEquiv : (Z ⟶ (h.group E T).X) ≃* h.families T Z where
  toEquiv := h.points E T Z
  map_mul' x y := by
    let V := h.space E T
    change Z ⟶ V at x y
    let j := h.points E T (V ⊗ V) (fst V V) * h.points E T (V ⊗ V) (snd V V)
    change h.points E T Z (lift x y ≫ (h.points E T (V ⊗ V)).symm j) =
      h.points E T Z x * h.points E T Z y
    rw [← h.restrict_points, Equiv.apply_symm_apply]
    unfold j
    rw [map_mul, h.restrict_points, h.restrict_points, lift_fst, lift_snd]

/-- Evaluation in one frame, after any change of test scheme. -/
def coord (a : W ⟶ (Over.map T.bundle.hom).obj Z) (e : LineFrame D W) :
    (Z ⟶ (h.group E T).X) →* (Over.mk (T.chart e (a ≫ basePoint Z)).left ⟶ J.X) where
  toFun x := (h.pointsMulEquiv E T Z x).val W a e
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

theorem coord_left (a : W ⟶ (Over.map T.bundle.hom).obj Z) (e : LineFrame D W)
    (x : Z ⟶ (h.group E T).X) :
    (h.coord E T Z a e x).left = (E.chart e (a ≫ h.total E T Z x)).left := rfl

instance [IsCommMonObj J.X] : IsCommMonObj (h.group E T).X := by
  apply (isCommMonObj_iff_isMulCommutative _).2
  intro Z
  refine ⟨⟨fun x y => ?_⟩⟩
  apply (h.pointsMulEquiv E T Z).injective
  rw [map_mul, map_mul, mul_comm]

/-- The commutative group scheme over the twisted base. -/
abbrev commGroup [IsCommMonObj J.X] : CommGroupScheme T.bundle.left where
  toGrp := h.group E T

instance [IsAffineHom J.X.hom] : IsAffineHom (h.group E T).X.hom := by
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} := by
    set_option backward.isDefEq.respectTransparency false in infer_instance
  exact Dilation.Equivariant.map_property h.overBase E T @IsAffineHom (show IsAffineHom J.X.hom from
    inferInstance)

instance [Smooth J.X.hom] : Smooth (h.group E T).X.hom := by
  have : IsZariskiLocalAtTarget @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  exact Dilation.Equivariant.map_property h.overBase E T @Smooth (show Smooth J.X.hom from
    inferInstance)

end GroupDilation
end Langlands.Ngo.Hitchin
