import Langlands.Ngo.Hitchin.SpectralPolynomial
import Langlands.Ngo.Hitchin.LineTwistSheaf
import Langlands.Ngo.Hitchin.Cameral
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # The spectral curve as a pullback of a twisted incidence map -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin.Spectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B Y : Scheme.{u}} {Z Z' : Over Y} {n : ℕ}

/-- Relative affine space with a finite ordered list of coordinates. -/
abbrev space (Y : Scheme.{u}) (n : ℕ) : Over Y := Over.mk (𝔸(ULift.{u} (Fin n); Y) ↘ Y)

def points (Z : Over Y) (n : ℕ) : (Z ⟶ space Y n) ≃ (Fin n → Γ(Z.left, ⊤)) where
  toFun x i := x.left.appTop (AffineSpace.coord Y (ULift.up i))
  invFun v := Over.homMk (AffineSpace.homOfVector Z.hom (fun i : ULift.{u} (Fin n) => v i.down))
    (AffineSpace.homOfVector_over _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over _ _).trans (Over.w x).symm
    · rintro ⟨i⟩
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  right_inv v := by
    funext i
    exact AffineSpace.homOfVector_appTop_coord _ _ (ULift.up i)

theorem points_natural (f : Z' ⟶ Z) (x : Z ⟶ space Y n) :
    points Z' n (f ≫ x) = f.left.appTop.hom ∘ points Z n x := rfl

/-- Diagonal action on the affine coordinates with specified weights. -/
def dilation (Y : Scheme.{u}) (w : Fin n → ℕ) : Dilation (space Y n) where
  act {Z} r x := (points Z n).symm (scale w r.val (points Z n x))
  act_one {Z} x := by
    apply (points Z n).injective
    funext i
    simp [scale]
  act_mul {Z} r s x := by
    apply (points Z n).injective
    funext i
    simp [scale, mul_pow, mul_assoc]
  naturality {Z Z'} f r x := by
    apply (points Z' n).injective
    rw [points_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, points_natural]
    funext i
    simp [scale]

/-- The universal map forgetting the distinguished root. -/
def forgetRoot (Y : Scheme.{u}) (n : ℕ) : space Y (n + 1) ⟶ space Y (n + 1) :=
  (points _ _).symm (coefficients (points (space Y (n + 1)) (n + 1) (𝟙 _)))

theorem points_forgetRoot (x : Z ⟶ space Y (n + 1)) :
    points Z (n + 1) (x ≫ forgetRoot Y n) = coefficients (points Z (n + 1) x) := by
  rw [points_natural, forgetRoot, Equiv.apply_symm_apply, ← coefficients_map,
    ← points_natural, Category.comp_id]

theorem forgetRoot_equivariant (Y : Scheme.{u}) (n : ℕ) :
    (dilation Y (rootWeight (n := n))).Equivariant (dilation Y weight) (forgetRoot Y n) := by
  intro Z r x
  apply (points Z _).injective
  rw [points_forgetRoot]
  simp only [dilation, Equiv.apply_symm_apply, coefficients_scale, points_forgetRoot]

variable (D : LineBundle Y)

/-- The coefficient bundle of monic polynomials of degree `n`. -/
abbrev coefficientBundle (n : ℕ) := twistedBundle (dilation Y (weight (n := n))) D

/-- The bundle of degree `n+1` polynomials with a distinguished root. -/
abbrev incidenceBundle (n : ℕ) := twistedBundle (dilation Y (rootWeight (n := n))) D

/-- Forgetting the distinguished root after the twist by the line bundle. -/
abbrev incidenceMap (n : ℕ) : incidenceBundle D n ⟶ coefficientBundle D (n + 1) :=
  twistedMap (forgetRoot_equivariant Y n) D

variable {D}

/-- Coordinates in a frame of a twist by diagonal weights. -/
def chart {w : Fin n → ℕ} (T : LineTwist (dilation Y w) D) (e : LineFrame D Z) :
    (Z ⟶ T.bundle) ≃ (Fin n → Γ(Z.left, ⊤)) :=
  (T.chart e).trans (points Z n)

variable (I : LineTwist (dilation Y (rootWeight (n := n))) D)
  (A : LineTwist (dilation Y (weight (n := n+1))) D)

theorem incidenceMap_chart (e : LineFrame D Z) (x : Z ⟶ I.bundle) :
    chart A e (x ≫ Dilation.Equivariant.map (forgetRoot_equivariant Y n) I A) =
      coefficients (chart I e x) :=
  (congrArg (points Z (n + 1)) (Dilation.Equivariant.map_chart (forgetRoot_equivariant Y n) I A e x)).trans
    (points_forgetRoot (I.chart e x))

/-- On every framed test scheme the incidence map has precisely the spectral roots as fibres. -/
def rootsEquiv (e : LineFrame D Z) (a : Z ⟶ A.bundle) :
    {x : Z ⟶ I.bundle // x ≫ Dilation.Equivariant.map (forgetRoot_equivariant Y n) I A = a} ≃
      {t : Γ(Z.left, ⊤) // (polynomial (n + 1) (chart A e a)).eval t = 0} where
  toFun x := ⟨root (chart I e x.val), by
    rw [← congrArg (chart A e) x.property, incidenceMap_chart]
    exact eval_coefficients _⟩
  invFun t := ⟨(chart I e).symm (insertRoot (chart A e a) t.val), by
    apply (chart A e).injective
    rw [incidenceMap_chart, Equiv.apply_symm_apply, coefficients_insert t.property]⟩
  left_inv x := by
    apply Subtype.ext
    apply (chart I e).injective
    dsimp only
    rw [Equiv.apply_symm_apply, ← congrArg (chart A e) x.property, incidenceMap_chart, insert_coefficients]
  right_inv t := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply, root_insert]

/-- The root transforms as a coordinate in the twisting line. -/
theorem root_change (e e' : LineFrame D Z) (x : Z ⟶ I.bundle) :
    root (chart I e' x) = (e.ratio e').val * root (chart I e x) := by
  simp only [chart, Equiv.trans_apply, I.chart_change e e', dilation, Equiv.apply_symm_apply,
    root_scale]

theorem root_natural (e : LineFrame D Z) (x : Z ⟶ I.bundle) (f : Z' ⟶ Z) :
    root (chart I (e.restrict f) (f ≫ x)) = f.left.appTop (root (chart I e x)) := by
  simp only [chart, Equiv.trans_apply, ← I.chart_natural, points_natural]
  rfl

/-- A point of the base change is a lift of the coefficient map. -/
def liftEquiv {C V : Over Y} (p : V ⟶ C) (a : Z ⟶ C) (W : Over Z.left) :
    (W ⟶ Over.mk (pullback.snd p.left a.left)) ≃
      {x : (Over.map Z.hom).obj W ⟶ V // x ≫ p = testProjection Z W ≫ a} where
  toFun u := by
    have h : (u.left ≫ pullback.fst p.left a.left) ≫ p.left = W.hom ≫ a.left := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ a.left) (Over.w u)
    refine ⟨Over.homMk (u.left ≫ pullback.fst p.left a.left) ?_, Over.OverMorphism.ext h⟩
    rw [← Over.w p, ← Category.assoc, h, Category.assoc, Over.w a]
    rfl
  invFun x := Over.homMk (pullback.lift x.val.left W.hom
    (congrArg CommaMorphism.left x.property)) (pullback.lift_snd _ _ _)
  left_inv u := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w u).symm
  right_inv x := Subtype.ext (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- Pullback of the twisted incidence map for arbitrary chosen twists. -/
abbrev baseChange (a : Z ⟶ A.bundle) : Over Z.left :=
  Over.mk (pullback.snd (Dilation.Equivariant.map (forgetRoot_equivariant Y n) I A).left a.left)

/-- The spectral curve represents the root equation in every line frame. -/
def coverPoints (a : Z ⟶ A.bundle) (W : Over Z.left)
    (e : LineFrame D ((Over.map Z.hom).obj W)) :
    (W ⟶ baseChange I A a) ≃ {t : Γ(W.left, ⊤) // (polynomial (n + 1)
      (chart A e (testProjection Z W ≫ a))).eval t = 0} :=
  (liftEquiv (Dilation.Equivariant.map (forgetRoot_equivariant Y n) I A) a W).trans
    (rootsEquiv I A e (testProjection Z W ≫ a))

variable (X : Over B) {S : Over B} {D₀ : LineBundle X.left}
  (a : Parameter X (coefficientBundle D₀ (n + 1)) S)

/-- The spectral cover of the curve family for a characteristic parameter. -/
def cover : Over (family X S).left :=
  baseChange (n := n) (scalarTwist (dilation X.left rootWeight) D₀)
    (scalarTwist (dilation X.left weight) D₀) a

/-- The spectral curve as a scheme over the parameter scheme. -/
def curve : Over S.left := Over.mk ((cover X a).hom ≫ projection X S)

/-- The map to the original curve family. -/
abbrev π : (curve X a).left ⟶ (family X S).left := (cover X a).hom

theorem π_projection : π X a ≫ projection X S = (curve X a).hom := rfl

theorem isPullback : IsPullback (pullback.fst (incidenceMap D₀ n).left a.left)
    (π X a) (incidenceMap D₀ n).left a.left := IsPullback.of_hasPullback _ _

end Langlands.Ngo.Hitchin.Spectral
