import Langlands.Ngo.TwistedKostantSquare
import Langlands.Ngo.Hitchin.DilationOfGm
import Langlands.Ngo.Hitchin.LineTwistAction
import Langlands.Ngo.Hitchin.LineTwistOpen
import Langlands.Ngo.Hitchin.Regular

/-! # The Kostant pair associated with a square root of a line bundle -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.SchemeModule Langlands.SchemeModule.RigidifiedModule
open scoped CategoryTheory.MonObj CategoryTheory.Obj CategoryTheory.MonoidalCategory
universe u v w z

namespace Langlands.Ngo.Hitchin

variable {S : Scheme.{u}} {D L : LineBundle S} {T R : Over S}

namespace LineFrame

variable (θ : tensorObj L.obj L.obj ≅ D.obj)

/-- The frame on the original line induced by a frame of the chosen square root. -/
def square (e : LineFrame L T) : LineFrame D T :=
  (Scheme.Modules.pullback T.hom).mapIso θ.symm ≪≫
    tensorPullbackTrivialization pullbackTensorComparisonIsIso T.hom e e

theorem square_restrict (e : LineFrame L T) (i : R ⟶ T) :
    (e.square θ).restrict i = (e.restrict i).square θ := by
  unfold square restrict
  rw [evaluateFrame_mapIso, evaluateFrame_tensorPullbackTrivialization]

theorem square_ratio (e e' : LineFrame L T) :
    (e.square θ).ratio (e'.square θ) = (e.ratio e') ^ 2 := by
  have h : e'.square θ = e.square θ ≪≫ (e.symm ≪≫ e') ≪≫ (e.symm ≪≫ e') := by
    unfold square
    rw [Iso.trans_assoc, ← Iso.trans_assoc (tensorPullbackTrivialization _ _ _ _),
      ← tensorPullbackTrivialization_trans_left, ← tensorPullbackTrivialization_trans_right]
    simp
  rw [h, ratio, Iso.symm_self_id_assoc, structureAutScalar_trans, sq]
  rfl

end LineFrame

/-- The section and the two actions needed for the square root construction. -/
structure SquareAction (G : GroupScheme S) (V C : Over S) where
  adjoint : SchemeAction G V
  space : Dilation V
  base : Dilation C
  principal : (Gm S).toGrp ⟶ G
  characteristic : V ⟶ C
  sectionMap : C ⟶ V
  section_comp : sectionMap ≫ characteristic = 𝟙 C
  invariant : adjoint.IsInvariant characteristic
  commutes : space.Commutes adjoint
  equivariant : space.Equivariant base characteristic
  square {T : Over S} (r : Γ(T.left, ⊤)ˣ) (x : T ⟶ C) :
    base.act (r ^ 2) x ≫ sectionMap =
      adjoint.act ((Gm.pointsEquiv S T).symm r ≫ principal.hom.hom)
        (space.act (r ^ 2) (x ≫ sectionMap))

namespace SquareAction

variable {G : GroupScheme S} {V C : Over S} (K : SquareAction G V C)
  (M : LineTwist K.space D) (N : LineTwist K.base D)

/-- Invariance for the twisted characteristic morphism in the Higgs pair convention. -/
theorem invariant_twist :
    letI := Dilation.Commutes.action K.commutes M
    HiggsPair.Invariant G (Dilation.Equivariant.map K.equivariant M N) := by
  have h := Dilation.Commutes.invariant K.commutes M N K.equivariant K.invariant (G.X ⊗ M.bundle)
    (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _)
  rw [SchemeAction.act, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] at h
  exact h

variable (θ : tensorObj L.obj L.obj ≅ D.obj) (a : Over.mk (𝟙 S) ⟶ N.bundle)

/-- A Higgs pair in square root frames. The frame points specify the extension of
structure group and the field equation specifies its descended equivariant map. -/
structure Section where
  pair : @HiggsPair S G M.bundle (Dilation.Commutes.action K.commutes M)
  point {T : Over S} :
    letI := Dilation.Commutes.action K.commutes M
    LineFrame L T → (T ⟶ pair.bundle.X)
  naturality {T R : Over S} (i : R ⟶ T) (e : LineFrame L T) :
    i ≫ point e = point (e.restrict i)
  change {T : Over S} (e e' : LineFrame L T) :
    letI := Dilation.Commutes.action K.commutes M
    point e' = ((Gm.pointsEquiv S T).symm (e.ratio e') ≫ K.principal.hom.hom) • point e
  field {T : Over S} (e : LineFrame L T) :
    letI := Dilation.Commutes.action K.commutes M
    M.chart (e.square θ) (point e ≫ pair.fieldMap.hom) =
      N.chart (e.square θ) (Over.homMk T.hom (Category.comp_id _) ≫ a) ≫ K.sectionMap
  characteristic :
    letI := Dilation.Commutes.action K.commutes M
    pair.characteristic (Dilation.Equivariant.map K.equivariant M N) (K.invariant_twist M N) = a.left
  regular (O : V.left.Opens) (hO : K.space.Stable O) (hs : Set.range K.sectionMap.left ⊆ O) :
    letI := Dilation.Commutes.action K.commutes M
    pair.fieldOpen (M.twistOpen O) = ⊤

end SquareAction
end Langlands.Ngo.Hitchin

namespace Langlands.Ngo

open Hitchin Langlands.GroupScheme.Lie

/-- The commuting scalar and adjoint actions on a pinned form provide the
square action, using the descended principal cocharacter. -/
def ToralTwist.KostantPair.squareAction
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (hg : GoodCharacteristic k p.base)
    {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum} {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : ToralTwist.KostantPair p e A B V W U χ ε) {δ : ToralDilation k P}
    (E : A.Dilation δ) (L : B.LieDilation V W U) : SquareAction B.bundle U.X A.base.bundle where
  adjoint := U.adjointAction
  space := Hitchin.Dilation.ofGm L.action
  base := Hitchin.Dilation.ofGm E.baseAction
  principal := (B.pinnedPrincipal p β).cocharacter
  characteristic := K.pair.characteristic
  sectionMap := K.pair.sectionMap
  section_comp := K.section_comp
  invariant _ := K.adjoint
  commutes r g x := L.adjoint g _ x
  equivariant := (Hitchin.Dilation.ofGm_equivariant_iff _ _ _).mpr (K.dilation E L hg)
  square r x := by
    rw [Hitchin.Dilation.ofGm_act, Hitchin.Dilation.ofGm_act, map_pow]
    exact K.square E L (B.pinnedPrincipal p β) hg _ x

/-- Ngô, Lemma 2.2.5, in the generality of a section equivariant for the
principal cocharacter and squaring. -/
def KostantSquareRootStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {V C : Over S} (K : SquareAction G V C) {D L : LineBundle S}
    (θ : tensorObj L.obj L.obj ≅ D.obj) (M : LineTwist K.space D) (N : LineTwist K.base D)
    (a : Over.mk (𝟙 S) ⟶ N.bundle), Nonempty (K.Section M N θ a)

end Langlands.Ngo
