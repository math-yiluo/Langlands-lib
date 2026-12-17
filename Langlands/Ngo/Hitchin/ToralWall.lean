import Langlands.Ngo.Hitchin.DilationOfGm
import Langlands.Ngo.Hitchin.LineTwistSheaf
import Langlands.Ngo.ToralTwistWeyl

/-! # Root sections on the toral bundle with a splitting frame -/

noncomputable section

universe u v w z

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.SchemeModule
open Langlands.SchemeModule.RigidifiedModule Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

section Charts

variable {Θ : Type v} [Group Θ] {S : Scheme.{u}} {ρ : EtaleRightTorsor S Θ}
  {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] {I : Type w} {N : Type z}
  [AddCommGroup N] {Q : RootDatum I M N} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : Θ →* Q.Aut} [Finite I] {A : ToralTwist f ρ a} {δ : ToralDilation R Q}
  (E : A.Dilation δ) (D : LineBundle S)

/-- The Weyl action in a line frame is the action on the untwisted toral bundle. -/
def IsLineTwistedAction (W : A.Weyl)
    (α : SchemeAction W.group (twistedBundle (.ofGm E.spaceAction) D)) : Prop :=
  ∀ (Z : Over S) (e : LineFrame D Z) (h : Z ⟶ W.group.X)
    (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D),
    let c := (scalarTwist (.ofGm E.spaceAction) D).chart e
    c (α.act h t) = W.action.act h (c t)

/-- Value of a root on the toral coordinate in a line frame and an outer frame. -/
def framedRootValue {Z : Over S} (e : LineFrame D Z) (s : ρ.F.obj (op Z))
    (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D) (i : I) : Γ(Z.left, ⊤) :=
  let c := (scalarTwist (.ofGm E.spaceAction) D).chart e t
  let b := (A.space.chart s).symm c
  (b.left ≫ Limits.pullback.fst _ _).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (toralAlgebra R M))).inv (toralLinear R (Q.root i)))

/-- A section of the pulled back line represents a root if its expression in
all line frames after arbitrary base change is the corresponding root value. -/
def RepresentsRoot {Z : Over S} (s : ρ.F.obj (op Z))
    (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D) (i : I)
    (b : structureModule Z.left ⟶ (Scheme.Modules.pullback Z.hom).obj D.obj) : Prop :=
  ∀ (Y : Over S) (g : Y ⟶ Z) (e : LineFrame D Y),
    (pullbackUnitIso g.left).inv ≫ (Scheme.Modules.pullback g.left).map b ≫
      (compIso g.left Z.hom Y.hom (Over.w g) D.obj).hom ≫ e.hom =
      structureMulHom (framedRootValue E D e (ρ.F.map g.op s) (g ≫ t) i)

end Charts

/-- The wall of a root is cut out by a line bundle section. Each point of
its zero scheme is fixed by the corresponding reflection. -/
def ToralWallSectionStatement : Prop :=
  ∀ (Θ : Type v) [Group Θ] (S : Scheme.{u}) (ρ : EtaleRightTorsor S Θ)
    (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] (I : Type w) (N : Type z)
    [AddCommGroup N] (Q : RootDatum I M N) (f : S ⟶ Spec (CommRingCat.of R))
    (a : Θ →* Q.Aut) [Finite I] (A : ToralTwist f ρ a) (δ : ToralDilation R Q)
    (E : A.Dilation δ) (D : LineBundle S) (Z : Over S) (s : ρ.F.obj (op Z))
    (t : Z ⟶ twistedBundle (.ofGm E.spaceAction) D) (i : I),
    (∃! b, RepresentsRoot E D s t i b) ∧
    ∀ b, RepresentsRoot E D s t i b →
      ∀ (W : A.Weyl) (α : SchemeAction W.group (twistedBundle (.ofGm E.spaceAction) D)),
        IsLineTwistedAction E D W α → ∀ (Y : Over S) (g : Y ⟶ Z),
        (Scheme.Modules.pullback g.left).map b = 0 →
        α.act (g ≫ W.chart s (ConstantFinite.point Z (RootPairing.weylGroup.ofIdx Q i)))
          (g ≫ t) = g ≫ t

end Langlands.Ngo.Hitchin
