import Langlands.Ngo.Endoscopy.Induction
import Langlands.Ngo.EtaleTwistMap
import Langlands.GroupScheme.SemidirectProduct

/-! Group scheme twists in étale frames. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open GroupScheme EtaleRightTorsor

universe u v

variable {X X' : Scheme.{u}} {D E : Type v} [Group D] [Group E]

/-- A group scheme with multiplicative coordinates in each frame of the torsor. -/
structure TwistedGroup (ρ : EtaleRightTorsor X D) {Y : GroupScheme X} (a : D →* Aut Y) where
  bundle : GroupScheme X
  chart {T : Over X} : ρ.F.obj (op T) → ((T ⟶ Y.X) ≃* (T ⟶ bundle.X))
  naturality {S T : Over X} (f : S ⟶ T) (e : ρ.F.obj (op T)) (x : T ⟶ Y.X) :
    chart (ρ.F.map f.op e) (f ≫ x) = f ≫ chart e x
  changeFrame {T : Over X} (e : ρ.F.obj (op T)) (d : D) (x : T ⟶ Y.X) :
    chart (ρ.act e (LocallyConstant.const T.left d)) x = chart e (x ≫ (a d).asIso.hom.hom.hom)

namespace TwistedGroup

variable {Y : GroupScheme X} {ρ : EtaleRightTorsor X D} {a : D →* Aut Y} (B : TwistedGroup ρ a)

/-- Action on the underlying space. -/
def spaceAction (a : D →* Aut Y) : D →* Aut Y.X :=
  ((Grp.forget (Over X)).mapAut Y).comp a

/-- Forget the multiplication in every chart. -/
def space : TwistedSpace ρ (spaceAction a) where
  bundle := B.bundle.X
  chart e := (B.chart e).toEquiv
  naturality := B.naturality
  changeFrame := B.changeFrame

/-- The group on a pulled-back twist uses the slice adjunction on points. -/
def pullback (g : X' ⟶ X) :
    TwistedGroup (ρ.pullback g) (((GroupScheme.baseChange g).mapAut Y).comp a) where
  bundle := (GroupScheme.baseChange g).obj B.bundle
  chart {T} e := (baseChangePointsEquiv g Y T).trans
    ((B.chart (T := (Over.map g).obj T) e).trans (baseChangePointsEquiv g B.bundle T).symm)
  naturality := (B.space.pullback g).naturality
  changeFrame := (B.space.pullback g).changeFrame

/-- Restrict the charts along an equivariant map of frame torsors. -/
def restrict {P : EtaleRightTorsor X E} {f : E →* D} (c : ChangeOfGroup P ρ f) :
    TwistedGroup P (a.comp f) where
  bundle := B.bundle
  chart {T} e := B.chart (c.map.app (op T) e)
  naturality {S T} h e x := by
    rw [← B.naturality, ← NatTrans.naturality_apply]
  changeFrame {T} e d x := by
    rw [c.map_act]
    exact B.changeFrame _ (f d) x

/-- A frame gives a local isomorphism of group schemes. -/
def chartIso {T : Over X} (e : ρ.F.obj (op T)) :
    (GroupScheme.baseChange T.hom).obj Y ≅ (GroupScheme.baseChange T.hom).obj B.bundle := by
  let i : ((GroupScheme.baseChange T.hom).obj Y).X ≅
      ((GroupScheme.baseChange T.hom).obj B.bundle).X := B.space.chartIso e
  haveI : IsMonHom i.hom := Semidirect.isMonHom_of_mul_comp i.hom (by
    intro S x y
    have hi (z : S ⟶ ((GroupScheme.baseChange T.hom).obj Y).X) :
        z ≫ i.hom = (B.pullback T.hom).chart (TwistedSpace.frameOver ρ e S) z :=
      B.space.chartIso_apply e z
    rw [hi, hi, hi]
    exact map_mul ((B.pullback T.hom).chart (TwistedSpace.frameOver ρ e S)) x y)
  exact Grp.mkIso' i

theorem chartIso_apply {T : Over X} (e : ρ.F.obj (op T)) {S : Over T.left}
    (x : S ⟶ ((GroupScheme.baseChange T.hom).obj Y).X) :
    x ≫ (B.chartIso e).hom.hom.hom =
      (B.pullback T.hom).chart (TwistedSpace.frameOver ρ e S) x :=
  B.space.chartIso_apply e x

end TwistedGroup

/-- The group law descends to the given twisted space of a group scheme. -/
def GroupTwistStatement : Prop :=
  TwistMapStatement.{u,v} →
  ∀ {X : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor X D}
    {Y : GroupScheme X} {a : D →* Aut Y} (B : TwistedSpace ρ (TwistedGroup.spaceAction a)),
    ∃ _ : GrpObj B.bundle, ∀ {T : Over X} (e : ρ.F.obj (op T)) (x y : T ⟶ Y.X),
      B.chart e (x * y) = B.chart e x * B.chart e y

theorem TwistedGroup.exists_of_descent (A : AffineTwistStatement.{u,v})
    (M : TwistMapStatement.{u,v}) (H : GroupTwistStatement.{u,v})
    (ρ : EtaleRightTorsor X D) {Y : GroupScheme X} [IsAffineHom Y.X.hom] (a : D →* Aut Y) :
    ∃ B : TwistedGroup ρ a, IsAffineHom B.bundle.X.hom := by
  obtain ⟨B,hB⟩ := A ρ (spaceAction a)
  obtain ⟨g,hg⟩ := H M B
  exact ⟨⟨Grp.mk B.bundle, fun e => { (B.chart e) with map_mul' := hg e },
    B.naturality, B.changeFrame⟩, hB⟩

end Langlands.Ngo
