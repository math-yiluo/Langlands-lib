import Langlands.Ngo.Hitchin.Base
import Langlands.AlgebraicGeometry.Modules.TensorFrameRatio
import Langlands.AlgebraicGeometry.Picard.LineBundlePullback

/-! # Twisting a scheme with scalar action by a line bundle

Ngô, Chapter 4, p. 56. Describe a point by its coordinates in all
trivializations of the line bundle after arbitrary base change.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.SchemeModule Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C C' Z Z' Z'' : Over Y}

/-- An action of the multiplicative group on the functor of points. -/
structure Dilation (C : Over Y) where
  act {Z : Over Y} : Γ(Z.left, ⊤)ˣ → (Z ⟶ C) → (Z ⟶ C)
  act_one {Z : Over Y} (x : Z ⟶ C) : act 1 x = x
  act_mul {Z : Over Y} (r s : Γ(Z.left, ⊤)ˣ) (x : Z ⟶ C) : act (r * s) x = act r (act s x)
  naturality {Z Z' : Over Y} (f : Z' ⟶ Z) (r : Γ(Z.left, ⊤)ˣ) (x : Z ⟶ C) :
    f ≫ act r x = act (Units.map f.left.appTop.hom.toMonoidHom r) (f ≫ x)

variable (D : LineBundle Y)

/-- A trivialization sends the line to the structure module. -/
abbrev LineFrame (Z : Over Y) :=
  (Scheme.Modules.pullback Z.hom).obj D.obj ≅ structureModule Z.left

/-- Local frames exist on the chosen trivializing neighborhoods. -/
def localFrame (y : Y) : LineFrame D (Over.mk (D.trivializingOpen y).ι) :=
  ((Scheme.Modules.restrictFunctorIsoPullback (D.trivializingOpen y).ι).app D.obj).symm ≪≫
    D.localTrivialization y

variable {D}

namespace LineFrame

def restrict (e : LineFrame D Z) (f : Z' ⟶ Z) : LineFrame D Z' :=
  evaluateFrame f.left (Over.w f) e

theorem restrict_comp (e : LineFrame D Z) (f : Z' ⟶ Z) (g : Z'' ⟶ Z') :
    (e.restrict f).restrict g = e.restrict (g ≫ f) :=
  evaluateFrame_iterate g.left f.left (Over.w f) (Over.w g) (Over.w (g ≫ f)) e

/-- If the old coordinate is `v`, the new coordinate is `ratio e e' * v`. -/
def ratio (e e' : LineFrame D Z) : Γ(Z.left, ⊤)ˣ :=
  structureAutScalar (e.symm ≪≫ e')

theorem ratio_self (e : LineFrame D Z) : ratio e e = 1 := by
  simp [ratio, structureAutScalar_refl]

theorem ratio_trans (e e' e'' : LineFrame D Z) :
    ratio e e'' = ratio e e' * ratio e' e'' := by
  unfold ratio
  rw [← structureAutScalar_trans]
  congr 1
  ext1
  simp

theorem ratio_restrict (e e' : LineFrame D Z) (f : Z' ⟶ Z) :
    ratio (e.restrict f) (e'.restrict f) = Units.map f.left.appTop.hom.toMonoidHom (ratio e e') := by
  unfold ratio restrict
  rw [← structureAutPullback_frames, structureAutScalar_pullback]

theorem restrict_id (e : LineFrame D Z) : e.restrict (𝟙 Z) = e := by
  let e' := e.restrict (𝟙 Z)
  have h := ratio_restrict e e' (𝟙 Z)
  rw [show e'.restrict (𝟙 Z) = e' by simp [e', restrict_comp], ratio_self] at h
  have hs : ratio e e' = 1 := by
    apply Units.ext
    exact (congrArg Units.val h).symm
  have he : e.symm ≪≫ e' = Iso.refl _ := structureAutScalar_injective
    (hs.trans structureAutScalar_refl.symm)
  have he' := congrArg (fun i => e ≪≫ i) he
  simpa [e'] using he'

end LineFrame

variable (δ : Dilation C) (D : LineBundle Y)

/-- Coordinates in every line trivialization over the test scheme, compatible
with restriction and with changing the trivialization. -/
@[ext] structure TwistedPoint (Z : Over Y) where
  coord {W : Over Y} : (W ⟶ Z) → LineFrame D W → (W ⟶ C)
  naturality {W W' : Over Y} (a : W ⟶ Z) (e : LineFrame D W) (f : W' ⟶ W) :
    f ≫ coord a e = coord (f ≫ a) (e.restrict f)
  changeFrame {W : Over Y} (a : W ⟶ Z) (e e' : LineFrame D W) :
    coord a e' = δ.act (e.ratio e') (coord a e)

namespace TwistedPoint

variable {δ D}

def restrict (x : TwistedPoint δ D Z) (f : Z' ⟶ Z) : TwistedPoint δ D Z' where
  coord a e := x.coord (a ≫ f) e
  naturality a e g := by rw [x.naturality, Category.assoc]
  changeFrame a e e' := x.changeFrame _ e e'

/-- Build a point from its coordinate in a single global frame. -/
def ofFrame (δ : Dilation C) (e : LineFrame D Z) (v : Z ⟶ C) : TwistedPoint δ D Z where
  coord a t := δ.act ((e.restrict a).ratio t) (a ≫ v)
  naturality a t f := by
    rw [δ.naturality, ← LineFrame.ratio_restrict, LineFrame.restrict_comp, Category.assoc]
  changeFrame a t t' := by
    rw [← δ.act_mul, mul_comm, ← LineFrame.ratio_trans]

/-- In any frame the twisted functor has exactly the points of the original scheme. -/
def frameEquiv (δ : Dilation C) (e : LineFrame D Z) : TwistedPoint δ D Z ≃ (Z ⟶ C) where
  toFun x := x.coord (𝟙 Z) e
  invFun := ofFrame δ e
  left_inv x := by
    apply TwistedPoint.ext
    funext W a t
    change δ.act ((e.restrict a).ratio t) (a ≫ x.coord (𝟙 Z) e) = x.coord a t
    rw [x.naturality, Category.comp_id, ← x.changeFrame]
  right_inv v := by
    change δ.act ((e.restrict (𝟙 Z)).ratio e) (𝟙 Z ≫ v) = v
    rw [LineFrame.restrict_id, LineFrame.ratio_self, δ.act_one, Category.id_comp]

end TwistedPoint

/-- The associated bundle functor on schemes over `Y`. -/
def lineTwistFunctor : Presheaf Y where
  obj Z := TwistedPoint δ D Z.unop
  map f := ↾fun x => x.restrict f.unop
  map_id Z := by
    apply ConcreteCategory.hom_ext
    intro x
    apply TwistedPoint.ext
    funext W a t
    change x.coord (a ≫ 𝟙 _) t = x.coord a t
    rw [Category.comp_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply TwistedPoint.ext
    funext W a t
    change x.coord (a ≫ g.unop ≫ f.unop) t = x.coord ((a ≫ g.unop) ≫ f.unop) t
    rw [Category.assoc]

/-- A scheme representing the scalar twist by `D`. -/
structure LineTwist where
  bundle : Over Y
  represents : (schemeYoneda Y).obj bundle ≅ lineTwistFunctor δ D

/-- A family of coefficient schemes indexed by the twisting line bundle. -/
abbrev coefficient {δ : Dilation C} (T : ∀ D : LineBundle Y, LineTwist δ D)
    (D : LineBundle Y) : Over Y := (T D).bundle

namespace LineTwist

variable {δ D} (T : LineTwist δ D)

/-- The point represented by a map to the twisted bundle. -/
def points (Z : Over Y) : (Z ⟶ T.bundle) ≃ TwistedPoint δ D Z :=
  Equiv.ulift.symm.trans (T.represents.app (op Z)).toEquiv

theorem points_natural (f : Z' ⟶ Z) (x : Z ⟶ T.bundle) :
    T.points Z' (f ≫ x) = (T.points Z x).restrict f :=
  types_congr_hom (T.represents.hom.naturality f.op) (ULift.up x)

/-- The coordinates of a point in a given trivialization of the line. -/
def chart (e : LineFrame D Z) : (Z ⟶ T.bundle) ≃ (Z ⟶ C) :=
  (T.points Z).trans (TwistedPoint.frameEquiv δ e)

theorem chart_natural (e : LineFrame D Z) (f : Z' ⟶ Z) (x : Z ⟶ T.bundle) :
    f ≫ T.chart e x = T.chart (e.restrict f) (f ≫ x) := by
  change f ≫ (T.points Z x).coord (𝟙 Z) e = (T.points Z' (f ≫ x)).coord _ _
  rw [TwistedPoint.naturality, T.points_natural, Category.comp_id]
  change _ = (T.points Z x).coord (𝟙 Z' ≫ f) _
  rw [Category.id_comp]

theorem chart_change (e e' : LineFrame D Z) (x : Z ⟶ T.bundle) :
    T.chart e' x = δ.act (e.ratio e') (T.chart e x) :=
  (T.points Z x).changeFrame _ _ _

end LineTwist

/-- Equivariance for the two scalar actions on schemes over the same base. -/
def Dilation.Equivariant (δ' : Dilation C') (φ : C ⟶ C') : Prop :=
  ∀ {Z : Over Y} (r : Γ(Z.left, ⊤)ˣ) (x : Z ⟶ C), δ.act r x ≫ φ = δ'.act r (x ≫ φ)

namespace Dilation.Equivariant

variable {δ D} {δ' : Dilation C'} {φ : C ⟶ C'} (h : δ.Equivariant δ' φ)

/-- Postcomposition in each frame descends to the associated bundle functor. -/
def mapPoint (x : TwistedPoint δ D Z) : TwistedPoint δ' D Z where
  coord a e := x.coord a e ≫ φ
  naturality a e f := by rw [← Category.assoc, x.naturality]
  changeFrame a e e' := by rw [x.changeFrame a e e', h]

variable (T : LineTwist δ D) (T' : LineTwist δ' D)

/-- The induced map of the twisted schemes, in particular for `χ` or `π`. -/
def map : T.bundle ⟶ T'.bundle :=
  (T'.points T.bundle).symm (h.mapPoint (T.points _ (𝟙 T.bundle)))

theorem map_chart (e : LineFrame D Z) (x : Z ⟶ T.bundle) :
    T'.chart e (x ≫ h.map T T') = T.chart e x ≫ φ := by
  change (T'.points Z (x ≫ _)).coord (𝟙 Z) e = (T.points Z x).coord (𝟙 Z) e ≫ φ
  rw [T'.points_natural, map, Equiv.apply_symm_apply]
  have he := T.points_natural x (𝟙 T.bundle)
  rw [Category.comp_id] at he
  rw [he]
  rfl

end Dilation.Equivariant
end Langlands.Ngo.Hitchin
