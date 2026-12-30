import Langlands.Ngo.Hitchin.PicardFrameExtension
import Langlands.GroupScheme.TorsorProductPullback
import Langlands.GroupScheme.TorsorTwistProof

/-! # Local classes of a contracted product of Picard torsors -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop TwistBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

section
variable {Y : Scheme.{u}} {K : GroupScheme Y} {D V : Over Y} (j : V ⟶ D)
  {B F : FppfTorsor K}

private def discLeg : (Over.map D.hom).obj (Over.mk j.left) ⟶ V :=
  Over.homMk (𝟙 V.left) ((Category.id_comp _).trans (Over.w j).symm)

private theorem point_discFramePoint (w : V ⟶ B.X) :
    point D.hom B.X (Over.mk j.left) (discFramePoint B j w) = discLeg j ≫ w := by
  apply Over.OverMorphism.ext
  change (discFramePoint B j w).left ≫ pullback.fst B.X.hom D.hom = 𝟙 _ ≫ w.left
  rw [Category.id_comp]
  exact pullback.lift_fst _ _ _

theorem discFramePoint_product (T : ContractedProduct B F) (w : V ⟶ B.X) (v : V ⟶ F.X) :
    discFramePoint T.Q j (lift w v ≫ T.q) =
      lift (discFramePoint B j w) (discFramePoint F j v) ≫ binary D.hom T.q := by
  apply (point D.hom T.Q.X (Over.mk j.left)).injective
  rw [point_discFramePoint, point_binary, point_discFramePoint, point_discFramePoint,
    comp_lift_assoc]
end

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{u} k) (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test R)) (J : CommGroupScheme C.left)
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "K₀" => fun x : X.left => CommRingCat.of (atPoint X x R)
local notation "d₀" => fun x : X.left => FamilyDisc.discMap X x R (δ x)
local notation "D₀" => fun x : X.left => Functor.obj (baseChange (d₀ x)) H₀
local notation "δ₀" => fun x : s => δ x
local notation "U₀" => away X R s hs

private local instance labelAffine (x : X.left) : IsAffineHom (D₀ x).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ (d₀ x)
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
private local instance labelFlat (x : X.left) : Flat (D₀ x).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) (d₀ x)))
private local instance labelLfp (x : X.left) : LocallyOfFinitePresentation (D₀ x).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation
    (pullback.snd (pullback.snd J.X.hom a.left) (d₀ x)))
private local instance labelComm (x : X.left) : IsCommMonObj (D₀ x).X :=
  inferInstanceAs (IsCommMonObj
    ((CommGroupScheme.baseChange (d₀ x)).obj (centralizer X J a)).X)

/-- Use multiplication by contracted products at every point. -/
@[instance_reducible] def localLabelGroup (x : X.left) : CommGroup (localLabel X R δ a J x) :=
  Loop.Picard.commGroup (k := K₀ x) twistedTorsorStatement (D₀ x) (selfTest (K₀ x))

attribute [local instance] localLabelGroup

variable {J} {B F : Picard X J a} (T : ContractedProduct B F)

theorem discFrameClass_product (x : s)
    (w : punctureAt X R s δ₀ x ⟶ B.X) (v : punctureAt X R s δ₀ x ⟶ F.X) :
    discFrameClass X R s δ₀ a T.Q x (lift w v ≫ T.q) =
      (discFrameClass X R s δ₀ a B x w : localLabel X R δ a J x) *
        discFrameClass X R s δ₀ a F x v := by
  let e := (Descent.pullbackComparison (d₀ x) (discSpec (selfTest (K₀ x))).hom (d₀ x)
    (selfTest_comp (k := K₀ x) (d₀ x)) H₀).symm
  unfold discFrameClass
  rw [discFramePoint_product]
  exact (Loop.Picard.mul_mk twistedTorsorStatement
    (framed e (B.pullback (d₀ x)) (discFramePoint B (punctureIn X R s δ₀ x) w))
    (framed e (F.pullback (d₀ x)) (discFramePoint F (punctureIn X R s δ₀ x) v))
    ((T.pullback (d₀ x)).changeGroup e)).symm

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]

/-- The family of all local classes of an open section, trivial off the marks. -/
def frameFamily (B : Picard X J a) (w : U₀ ⟶ B.X) : ∀ x, localLabel X R δ a J x :=
  extendLabels X R s δ a (sectionLabels X R s hs δ a B w)

theorem frameFamily_product (w : U₀ ⟶ B.X) (v : U₀ ⟶ F.X) :
    frameFamily X R s hs δ a T.Q (lift w v ≫ T.q) =
      frameFamily X R s hs δ a B w * frameFamily X R s hs δ a F v := by
  classical
  funext x
  rw [Pi.mul_apply]
  unfold frameFamily extendLabels
  by_cases hx : x ∈ s
  · simp only [dite_eq_left hx, sectionLabels, comp_lift_assoc]
    exact discFrameClass_product X R s δ a T ⟨x, hx⟩ _ _
  · simp only [dite_eq_right hx]
    exact (one_mul (1 : localLabel X R δ a J x)).symm

end Langlands.Ngo.Hitchin.DiscProduct
