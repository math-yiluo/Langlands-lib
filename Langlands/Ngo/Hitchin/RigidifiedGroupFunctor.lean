import Langlands.Ngo.Hitchin.FramedClasses
import Langlands.Ngo.Hitchin.RigidifiedRepresentation
import Langlands.GroupScheme.TorsorProductPullback
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-! # The relative commutative group of framed torsor classes -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme
open Langlands.GroupScheme.FppfTorsor.TwistBaseChange

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace FramedTorsor

variable {S : Scheme.{u}} (G : GroupScheme S) {U V : Over S} {A : Over U.left} {B : Over V.left}
  (f : U ⟶ V) (i : A.left ⟶ B.left) (hi : i ≫ B.hom = A.hom ≫ f.left)
  (P Q : Fiber G V B) (D : FppfTorsor.ContractedProduct P.torsor Q.torsor)

/-- Transport a contracted product along the same comparison of groups as
in the restriction of framed torsors. -/
def restrictProduct : FppfTorsor.ContractedProduct (restrictObj G f i hi P).torsor
    (restrictObj G f i hi Q).torsor :=
  (D.pullback f.left).changeGroup (FppfTorsor.groupComparison G f)

/-- Taking the product frame commutes with restriction along a square of marks. -/
theorem restrict_product :
    restrictObj G f i hi (P.product Q D) =
      (restrictObj G f i hi P).product (restrictObj G f i hi Q) (restrictProduct G f i hi P Q D) := by
  let j : (Over.map f.left).obj A ⟶ B := Over.homMk i hi
  let p := (point f.left P.torsor.X A).symm (j ≫ P.frame)
  let q := (point f.left Q.torsor.X A).symm (j ≫ Q.frame)
  apply congrArg (FramedTorsor.mk ((FppfTorsor.reindex G f).obj D.Q))
  apply (point f.left D.Q.X A).injective
  change point f.left D.Q.X A ((point f.left D.Q.X A).symm (j ≫ lift P.frame Q.frame ≫ D.q)) =
    point f.left D.Q.X A (lift p q ≫ binary f.left D.q)
  rw [Equiv.apply_symm_apply, point_binary, comp_lift_assoc]
  simp only [p, q, Equiv.apply_symm_apply]

/-- Pullback of isomorphism classes. -/
def restrictClasses : Classes ((GroupScheme.baseChange V.hom).obj G) B →
    Classes ((GroupScheme.baseChange U.hom).obj G) A :=
  Quotient.map (restrict G f i hi).obj (fun _ _ ⟨e⟩ => ⟨(restrict G f i hi).mapIso e⟩)

theorem restrictClasses_mul
    [IsCommMonObj ((GroupScheme.baseChange V.hom).obj G).X]
    [IsCommMonObj ((GroupScheme.baseChange U.hom).obj G).X]
    [IsAffineHom ((GroupScheme.baseChange V.hom).obj G).X.hom]
    [IsAffineHom ((GroupScheme.baseChange U.hom).obj G).X.hom]
    (a b : Classes ((GroupScheme.baseChange V.hom).obj G) B) :
    restrictClasses G f i hi (a * b) = restrictClasses G f i hi a * restrictClasses G f i hi b := by
  obtain ⟨R, rfl⟩ := cls_surjective a
  obtain ⟨T, rfl⟩ := cls_surjective b
  let W := R.contraction T
  change (restrictObj G f i hi (R.product T W)).cls =
    (restrictObj G f i hi R).cls * (restrictObj G f i hi T).cls
  rw [restrict_product, cls_product]

end FramedTorsor

open FramedTorsor

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

section BaseChange
variable {S : Scheme.{u}} (G : CommGroupScheme S) {T : Scheme.{u}} (b : T ⟶ S)

local instance commTest : IsCommMonObj ((GroupScheme.baseChange b).obj G.toGrp).X :=
  ((CommGroupScheme.baseChange b).obj G).comm

local instance affineTest [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange b).obj G.toGrp).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ b ‹IsAffineHom G.X.hom›

local instance flatTest [Flat G.X.hom] : Flat ((GroupScheme.baseChange b).obj G.toGrp).X.hom :=
  MorphismProperty.pullback_snd (P := @Flat) _ b ‹Flat G.X.hom›

local instance lfpTest [LocallyOfFinitePresentation G.X.hom] :
    LocallyOfFinitePresentation ((GroupScheme.baseChange b).obj G.toGrp).X.hom :=
  MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ b
    ‹LocallyOfFinitePresentation G.X.hom›

end BaseChange

attribute [local instance] commTest affineTest flatTest lfpTest

/-- Isomorphism classes of framed torsors as a presheaf of commutative groups. -/
def rigidifiedGroups : (Over A.left)ᵒᵖ ⥤ CommGrpCat.{u+1} where
  obj T := CommGrpCat.of (Classes ((GroupScheme.baseChange ((parameterTests X a).obj T.unop).hom).obj
    J.toGrp) (markedTest X (testProjection A T.unop ≫ x)))
  map f := CommGrpCat.ofHom (MonoidHom.mk' _ (restrictClasses_mul J.toGrp
    ((parameterTests X a).map f.unop) f.unop.left (testMark_natural X a x f.unop)))
  map_id T := by
    apply CommGrpCat.ext
    intro q
    exact types_congr_hom ((rigidifiedClasses X J a x).map_id T) q
  map_comp f g := by
    apply CommGrpCat.ext
    intro q
    exact types_congr_hom ((rigidifiedClasses X J a x).map_comp f g) q

/-- Forgetting the group structure recovers the framed class functor. -/
def rigidifiedGroupsForget : rigidifiedGroups X J a x ⋙ forget CommGrpCat ≅
    rigidifiedClasses X J a x := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The class with its commutative group structure. -/
def rigidifiedClass {T : Over A.left} (P : rigidifiedFiber X J a x T) :
    (rigidifiedGroups X J a x).obj (op T) := P.cls

/-- The product in the presheaf is induced by each contracted product. -/
theorem rigidifiedClass_product {T : Over A.left} (P Q : rigidifiedFiber X J a x T)
    (D : FppfTorsor.ContractedProduct P.torsor Q.torsor) :
    rigidifiedClass X J a x (P.product Q D) =
      rigidifiedClass X J a x P * rigidifiedClass X J a x Q :=
  P.cls_product Q D

/-- A contracted product is available on each test. -/
def rigidifiedContraction {T : Over A.left} (P Q : rigidifiedFiber X J a x T) :
    FppfTorsor.ContractedProduct P.torsor Q.torsor :=
  P.contraction Q

end Langlands.Ngo.Hitchin
