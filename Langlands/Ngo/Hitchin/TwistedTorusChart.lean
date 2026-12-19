import Langlands.Ngo.Hitchin.RegularTorusChart
import Langlands.Ngo.Hitchin.LineTwistGroup
import Langlands.Ngo.Hitchin.TwistedWeylAction
import Langlands.Ngo.Hitchin.WeylDeck
import Langlands.Ngo.WeylAction

/-! # The torus chart for the line bundle twist of the regular centralizer -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u v w z

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} {X : Over B} {C T P : Over X.left} {rs : C.left.Opens}
  {π : T ⟶ C} {V : Over C.left} {M : Type u} [AddCommGroup M]
  {J : CommGroupScheme C.left}

namespace RegularTorusFrame

/-- The lift regarded as a point over the curve. -/
def toralPoint (F : RegularTorusFrame rs π P V) : (Over.map C.hom).obj V ⟶ T :=
  Over.homMk F.b (by rw [← Over.w π, ← Category.assoc, F.toral]; rfl)

/-- The outer frame regarded as a point over the curve. -/
def outerPoint (F : RegularTorusFrame rs π P V) : (Over.map C.hom).obj V ⟶ P :=
  Over.homMk F.w F.outer

lemma toralPoint_base (F : RegularTorusFrame rs π P V) : F.toralPoint ≫ π = basePoint V :=
  Over.OverMorphism.ext F.toral

variable {Θ : Type v} [Group Θ] {L : GroupScheme X.left} {W : Type w} [Group W]
  {φ : Θ →* MulAut W}

/-- Right translation of a frame and lift. The inverse Weyl element acts
in the original frame and the outer frame changes by right multiplication. -/
def move (F : RegularTorusFrame rs π P V) (Z : DeckSections P L φ)
    (α : SchemeAction L T) (hπ : α.IsInvariant π) (q : SemidirectProduct W Θ φ) :
    RegularTorusFrame rs π P V where
  b := (α.act (F.outerPoint ≫ Z.coord q.left⁻¹) F.toralPoint).left
  w := (F.outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom).left
  toral := congrArg Over.Hom.left ((hπ _ _ F.toralPoint).trans F.toralPoint_base)
  regular := F.regular
  outer := Over.w (F.outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom)

end RegularTorusFrame

/-- Translating the frame and lift by a constant label acts on the character
in the same convention as `ToralTwist.CameralTorus.change`. -/
def RegularTorusChart.RespectsDeck (H : RegularTorusChart rs π P J M)
    {Θ : Type v} [Group Θ] {I : Type w} {N : Type z} [AddCommGroup N] {R : RootDatum I M N}
    (a : Θ →* R.Aut) {L : GroupScheme X.left} (Z : DeckSections P L (weylAction a))
    (α : SchemeAction L T) (hπ : α.IsInvariant π) : Prop :=
  ∀ {V : Over C.left} (F : RegularTorusFrame rs π P V)
    (q : R.weylGroup ⋊[weylAction a] Θ) (g : V ⟶ J.X) (χ : M),
    H.ev (F.move Z α hπ q) g (Multiplicative.ofAdd χ) =
      H.ev F g (Multiplicative.ofAdd ((weylLift a q).weightEquiv χ))

/-- Simultaneous scaling of a toral lift and a point of the total group
preserves evaluation in a fixed outer frame. -/
def RegularTorusChart.RespectsDilation (H : RegularTorusChart rs π P J M)
    (τ : Dilation T) (δ : Dilation C) (σ : Dilation ((Over.map C.hom).obj J.X)) : Prop :=
  ∀ {V : Over C.left} (F : RegularTorusFrame rs π P V) (r : Γ(V.left, ⊤)ˣ)
    (F' : RegularTorusFrame rs π P (Over.mk (δ.act r (basePoint V)).left))
    (g : V ⟶ J.X) (g' : Over.mk (δ.act r (basePoint V)).left ⟶ J.X),
    F'.b = (τ.act r F.toralPoint).left → F'.w = F.w →
    g'.left = (σ.act r ((Over.map C.hom).map g)).left → H.ev F' g' = H.ev F g

attribute [local instance] finite_weylGroup

variable {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {k : Type u} [CommRing k] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {f : X.left ⟶ Spec (.of k)} {a : Θ →* R.Aut}
  {A : ToralTwist f ρ a} {d : ToralDilation k R} (E : A.Dilation d) (D : LineBundle X.left)

/-- Interpret a framed point of the twisted regular open in the line frame `e`. -/
def RegularTorusFrame.untwist {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    RegularTorusFrame A.regular A.cover P
      (Over.mk ((scalarTwist (.ofGm E.baseAction) D).chart e (𝟙 _ ≫ basePoint V)).left) where
  b := ((scalarTwist (.ofGm E.spaceAction) D).chart e F.toralPoint).left
  w := F.w
  toral := by
    have h := Dilation.Equivariant.map_chart E.cover_equivariant
      (scalarTwist _ D) (scalarTwist _ D) e F.toralPoint
    change (scalarTwist (.ofGm E.baseAction) D).chart e (F.toralPoint ≫ E.twistedCover D) = _ at h
    rw [F.toralPoint_base] at h
    rw [Category.id_comp]
    exact congrArg Over.Hom.left h.symm
  regular := by
    rintro _ ⟨x, rfl⟩
    rw [Category.id_comp]
    change x ∈ ((scalarTwist _ D).chart e (basePoint V)).left ⁻¹ᵁ A.regular
    rw [← E.preimage_twistedRegular e]
    exact F.regular ⟨x, rfl⟩
  outer := F.outer.trans (Over.w ((scalarTwist (.ofGm E.baseAction) D).chart e
    (𝟙 _ ≫ basePoint V))).symm

/-- In each line frame the chart is obtained by evaluating the corresponding
untwisted group coordinate. -/
def RegularTorusChart.IsLineTwist {J : CommGroupScheme A.base.bundle.left}
    {σ : Dilation ((Over.map A.base.bundle.hom).obj J.X)}
    (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
    (H : RegularTorusChart A.regular A.cover P J M)
    (K : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P
      (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) M) : Prop :=
  ∀ {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) (g : V ⟶ _),
    K.ev F g = H.ev (F.untwist E D e)
      (h.coord (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D) V (𝟙 _) e g)

/-- Descent of the regular torus chart through the line bundle twist, with
its change of Weyl and outer frames. -/
def TwistedTorusChartStatement : Prop :=
  ∀ {B : Scheme.{u}} {X : Over B} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
    {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M] {I : Type w} [Finite I]
    {N : Type z} [AddCommGroup N] {R : RootDatum I M N} {f : X.left ⟶ Spec (.of k)}
    {a : Θ →* R.Aut} {A : ToralTwist f ρ a} {d : ToralDilation k R}
    (E : A.Dilation d) (D : LineBundle X.left) (W : A.Weyl)
    {P : Over X.left} (s : ρ.F.obj (op P))
    (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    {J : CommGroupScheme A.base.bundle.left} {σ : Dilation ((Over.map A.base.bundle.hom).obj J.X)}
    (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
    (H : RegularTorusChart A.regular A.cover P J M),
    H.RespectsDilation (.ofGm E.spaceAction) (.ofGm E.baseAction) σ →
    H.RespectsDeck a (W.deckSections s hs) W.action (fun _ => W.act_cover) →
    ∃! K : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P
        (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) M,
      H.IsLineTwist E D h K ∧
      K.RespectsDeck a (W.deckSections s hs) (W.twistedAction E D) (W.twistedAction_invariant E D)

end Langlands.Ngo.Hitchin
