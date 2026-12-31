import Langlands.Endoscopy.Weighted.FrameTestCoordinates
import Langlands.Endoscopy.Weighted.MarkedTwistChange
import Langlands.Endoscopy.Weighted.OpenLoopFrames

/-! # The torsor frame test for an open Higgs pair -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open Langlands.Endoscopy.Weighted.LoopPresentation
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FramedAction
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 9000

section
variable {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (W : Over S)

/-- Difference of global Picard factors in the arrow formula. -/
def torsorDifference (L R : FppfTorsor H) : FppfTorsor H := (tensorTorsors L.inverse R).Q

/-- Compare the source section with the product of the target and loop
sections under the transposed change of torsor. -/
def torsorFrameTest (Z R L : FppfTorsor H) (i : Z ≅ torsorDifference L R)
    (z : W ⟶ Z.X) (r : W ⟶ R.X) (l : W ⟶ L.X) : Prop :=
  (lift l z ≫ (tensorTorsors L Z).q) ≫ (transposeChange R L Z i).iso.hom = r

/-- Coordinates for a twisted family, with changes tested on sections. -/
abbrev TorsorCoordinates (H : GroupScheme S) [IsCommMonObj H.X] [IsAffineHom H.X.hom]
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {T : Type (u+1)} [Category.{u} T] (F : T ⥤ Type u)
    {I : Type v} {J : Type w} (sm : I → J → J) :=
  FrameCoordinates (Y := FppfTorsor H) torsorDifference (fun R => W ⟶ R.X) F
    (torsorFrameTest W) sm
end

section Higgs
open HiggsFiber
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} {P : HiggsFiber X a χ h}
  {U W : Over (family X S).left} (j : W ⟶ U)
  (p : Over.mk j.left ⟶ ((restrictFixed U.hom a h).obj P).P.X)
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] [Flat J.X.hom]
  [LocallyOfFinitePresentation J.X.hom]
  [IsAffineHom ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  [Flat ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  (reg : P.RegularOver E U.hom)
  (rel : ∀ A, LocallyRelated ((restrictFixed U.hom a h).obj P) A)
  {I : Picard X J a} (s : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X)
  {O : V.left.Opens} {rs : C.left.Opens} (he : E.IsRegularOn O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range (U.hom ≫ a.left) ⊆ rs)

local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd J.X.hom a.left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd J.X.hom a.left))

include he hu hi in
/-- The actual open action, evaluated at a reference point over a test
mapping into the regular open, has the torsor frame test. -/
def higgsFrameTest : FrameTest (restrictedFrames E P U.hom reg rel (I := I) s)
    torsorDifference (fun R => W ⟶ R.X) (fieldFrames (openValue j p ≫ P.liftField))
    (torsorFrameTest W) where
  shift M N R L := twistHomEquiv E (tensorTorsors L.inverse R) M N
  sectionAt Z g := unitLeg j ≫ point U.hom Z.X _ (s ≫ g.iso.hom)
  chart M f R := twistFrameChart he R (openFrameAt j p f)
    (regular_at_test j hu hi _) (openFrameAt_field j p f)
  evaluate M N R L Z f k g i v hv r l := by
    have hv' := openFrameAt_compare j p f reg rel s g i.hom k
      (twistHomEquiv E (tensorTorsors L.inverse R) M N v) hv
    have e := change_frame_iff E L he R Z i v (openFrameAt j p f) (openFrameAt j p k)
      (regular_at_test j hu hi _) (unitLeg j ≫ point U.hom Z.X _ (s ≫ g.iso.hom)) r l hv'
    exact Iff.intro (fun e' => e.mp (congrArg Subtype.val e'))
      (fun e' => Subtype.ext (e.mpr e'))

end Higgs

section
variable {B : Scheme.{u}} {X A : Over B} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C A} {x : A ⟶ X} (W : Over A.left)
    {T : Type (u+1)} [Category.{u} T] {F : T ⥤ Type u}
    {I : Type v} {M : Type w} {sm : I → M → M}
    [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
local notation "c₀" => testParameter X a W
local notation "y₀" => testProjection A W ≫ x
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J c₀)
local instance : IsAffineHom (H₀).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom (c₀).left inferInstance
local instance : Flat (H₀).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd J.X.hom (c₀).left))
local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd J.X.hom (c₀).left))

/-- On the test of a rigidified family, the comparison of frame coordinates
is precisely the arrow condition of the marked torsor charts. -/
def torsorChartsOfCoordinates
    (D : TorsorCoordinates (markedTest X y₀) H₀ F sm)
    (cover : ∀ Q, ∃ m R, Nonempty (Q ≅ D.pair m R)) :
    TorsorCharts (a := a) (x := x) W (D.presentation cover) F D.glue where
  sectionAt := D.sectionAt
  chart := D.chart
  comparison _ _ _ := Equiv.refl _
  evaluation m n P Q z h i := D.evaluate m n P.torsor Q.torsor ⟨⟨z,h⟩,i⟩ P.frame Q.frame
end

end Langlands.Ngo.Hitchin.DiscProduct
