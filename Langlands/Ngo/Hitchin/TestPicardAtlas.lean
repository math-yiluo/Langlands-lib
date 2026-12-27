import Langlands.Ngo.Hitchin.FrameChangeGroup
import Langlands.Ngo.Hitchin.KostantPicardAction

/-! # A smooth atlas of the specialized Picard stack from rigidification -/

noncomputable section
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace MarkedTests
variable {B S : Scheme.{u}} (D : MarkedTests B S) (Y : Over S) (L : Over B ⥤ Over Y.left)
    (e : D.L ≅ L ⋙ Over.map Y.hom)

/-- Factor the tests through `Y` and take the group already pulled back to `Y`. -/
def factor : MarkedTests B Y.left where
  G := (baseChange Y.hom).obj D.G
  L := L
  m := (D.transportTests e).m
  natural g := (D.transportTests e).natural g

/-- First compare the coefficient groups, then undo the transport of the marks. -/
def factorComparison : (D.factor Y L e).Comparison D :=
  (coefficientComparison D.G Y L (D.transportTests e).m (fun g => (D.transportTests e).natural g)).trans
    (D.transportComparison e)

end MarkedTests

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X) (T : Over A.left)

local notation "Y" => testCurve X A T
local notation "W" => Functor.obj (parameterTests X a) T
local notation "F" => Over.map T.hom ⋙ parameterTests X a
local notation "L" => Over.pullback (Over.hom Y) ⋙ Over.map (Over.hom W)

private def curveComponent (V : Over T.left) : (F).obj V ≅ (L).obj V := by
  let p := (Over.map A.hom).map (testProjection T V)
  let h := (family_isPullback X p).flip
  refine Over.isoMk h.isoPullback ?_
  change h.isoPullback.hom ≫ pullback.snd V.hom (Y).hom ≫ (W).hom = _
  erw [← Category.assoc, h.isoPullback_hom_snd]
  exact Over.w ((parameterTests X a).map (testProjection T V))

/-- A family over a test of `T` can also be formed by pulling back the curve over `T`.
The isomorphism respects the given map to the coefficient scheme. -/
def parameterCurveIso : (F) ≅ (L) :=
  NatIso.ofComponents (curveComponent X a T) (by
    intro V U g
    let v := (Over.map T.hom).map g
    let p := testProjection T V
    let q := testProjection T U
    let h := (family_isPullback X ((Over.map A.hom).map p)).flip
    let k := (family_isPullback X ((Over.map A.hom).map q)).flip
    apply Over.OverMorphism.ext
    change ((Over.pullback X.hom).map ((Over.map A.hom).map v)).left ≫ k.isoPullback.hom =
      h.isoPullback.hom ≫ ((Over.pullback (Y).hom).map g).left
    apply pullback.hom_ext (f := U.hom) (g := (Y).hom)
    · have eq : ((Over.pullback (Y).hom).map g).left ≫ pullback.fst U.hom (Y).hom =
          pullback.fst V.hom (Y).hom ≫ g.left := pullback.lift_fst _ _ _
      erw [Category.assoc, Category.assoc, eq, k.isoPullback_hom_fst,
        ← Category.assoc h.isoPullback.hom, h.isoPullback_hom_fst]
      exact (family_isPullback X ((Over.map A.hom).map v)).w
    · have eq : ((Over.pullback (Y).hom).map g).left ≫ pullback.snd U.hom (Y).hom =
          pullback.snd V.hom (Y).hom := Over.w _
      erw [Category.assoc, Category.assoc, eq, k.isoPullback_hom_snd, h.isoPullback_hom_snd]
      rw [← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun r => ((Over.pullback X.hom).map ((Over.map A.hom).map r)).left)
        (testProjection_natural T g))

namespace RigidifiedRepresentation
variable {X J a x} (R : RigidifiedRepresentation X J a x)
local notation "D" => markedParameterTests X J a x
local notation "E" => MarkedTests.factor (MarkedTests.changeBase D T) W (Over.pullback (Over.hom Y)) (parameterCurveIso X a T)

include R in
/-- The specialized Picard stack has an atlas by the base change of the
representing group, for arbitrary base change of the parameter. -/
theorem testAtlas [Smooth J.X.hom] [IsAffineHom J.X.hom] :
    HasLocallyFiniteTypeSmoothSchemeAtlas (testPicardStack X J a T) := by
  let i := ((D).changeBase T).factorComparison (W) (Over.pullback (Y).hom) (parameterCurveIso X a T)
  obtain ⟨P, hP⟩ := i.universal ((D).universal_changeBase R.universal T R.universal_framed)
  have : Smooth (E).G.X.hom := centralizer_smooth X J (testParameter X a T)
  have : IsAffineHom (E).G.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    _ _ ‹IsAffineHom J.X.hom›
  have : Smooth ((Over.pullback T.hom).obj R.group.X).hom :=
    inferInstanceAs (Smooth (pullback.snd R.group.X.hom T.hom))
  exact ⟨_, (E).forget P, inferInstance, (E).presentation P hP⟩

variable {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ A.left)
local notation "t" => Over.mk s

/-- For a smooth affine group with geometrically connected marked fibre,
rigidification suffices for the comparison with the components of the stack. -/
theorem stackComponentsOfRepresentation [Smooth J.X.hom] [IsAffineHom J.X.hom]
    [GeometricallyConnected (markedGroup X J a x).X.hom] [IsAlgClosed Ω] :
    let Z := testCurve X A t
    let H := testCentralizer X J a t
    ∃ e : _root_.ConnectedComponents (pullback s R.group.X.hom : Scheme) ≃
          pointComponents (picardIsoClasses Z H),
      ∀ P : rigidifiedFiber X J a x t, e (R.component P) =
        picardPointComponentsEquiv Z H (R.testAtlas t) (picardClass Z H P.torsor) :=
  R.stackComponents s (R.testAtlas t)

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj
namespace Langlands.Ngo
open Hitchin
namespace ToralTwist.KostantPair.Centralizer

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {P : RootDatum I M N} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {Θ : Type v} [Group Θ]
  {ρ : EtaleRightTorsor S Θ} {α : Θ →* P.Aut} {A : ToralTwist f ρ α}
  {β : Θ →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {sectionMap : toralBase k p.rootDatum ⟶ vectorScheme G}
  {K : KostantPair p e A B V W U χ sectionMap}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) sectionMap) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (D : LineBundle S)
local notation "X₀" => Over.mk f
local notation "C₀" => ToralTwist.Dilation.twistedBase (Centralizer.base H) D
local notation "J₀" => lineGroup H D

variable {Z : Over (Spec (CommRingCat.of k))}
  (a : Parameter (Over.mk f) (H.base.twistedBase D) Z)

/-- The full line-twisted centralizer is smooth affine, so a rigidified
representation supplies a smooth atlas after every specialization. -/
theorem lineTestAtlas (x : Z ⟶ X₀) (R : RigidifiedRepresentation X₀ J₀ a x) (T : Over Z.left) :
    HasLocallyFiniteTypeSmoothSchemeAtlas (testPicardStack X₀ J₀ a T) := by
  have : Smooth (J₀).X.hom := H.lineGroup_smooth D
  have : IsAffineHom (J₀).X.hom := H.lineGroup_affine D
  exact R.testAtlas T

variable {Ω : Type u} [Field Ω]
  (s : Spec (CommRingCat.of Ω) ⟶ Z.left)
local notation "t" => Over.mk s
local notation "rs₀" => ToralTwist.Dilation.twistedRegular (Centralizer.base H) D
local notation "π₀" => ToralTwist.Dilation.twistedCover (Centralizer.base H) D

/-- At a regular mark the component comparison for the full line-twisted
centralizer uses the torus chart and the rigidified representation. -/
theorem lineStackComponentsOfRepresentation [Module.Free ℤ M] [Module.Finite ℤ M]
    {P₀ : Over S} [Surjective P₀.hom] [Surjective ((π₀).left ∣_ rs₀)]
    (L : RegularTorusChart (X := X₀) (C := C₀) (T := H.base.twistedSpace D) rs₀ π₀ P₀ J₀ M)
    (x : Z ⟶ X₀) (hx : regularAt X₀ rs₀ a x = ⊤)
    (R : RigidifiedRepresentation X₀ J₀ a x) [IsAlgClosed Ω] :
    let Y := testCurve X₀ Z t
    let J := testCentralizer X₀ J₀ a t
    ∃ e : _root_.ConnectedComponents (pullback s R.group.X.hom : Scheme) ≃
          pointComponents (picardIsoClasses Y J),
      ∀ F : rigidifiedFiber X₀ J₀ a x t, e (R.component F) =
        picardPointComponentsEquiv Y J (H.lineTestAtlas D a x R t) (picardClass Y J F.torsor) :=
  H.lineStackComponents D a s L x hx R (H.lineTestAtlas D a x R t)

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
