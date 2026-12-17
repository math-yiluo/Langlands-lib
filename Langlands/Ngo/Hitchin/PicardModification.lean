import Langlands.Ngo.Hitchin.PicardFamilyComponents
import Langlands.GroupScheme.TorsorModification

/-!
# Interpolation by a modification of torsors in families

A transition on an elementary Nisnevich square of the whole curve family
induces geometric component assignments on the parameter space. This is
the gluing step in Ngô, Proposition 5.5.1.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.EtaleRelationQuotient

universe u

namespace Langlands.Ngo.Hitchin

/-- A square with an open piece, an étale piece identical over the reduced
closed complement, and their overlap. -/
structure ModificationSquare (S : Scheme.{u}) where
  U : Over S
  D : Over S
  K : Over S
  i : K ⟶ U
  j : K ⟶ D
  openPiece : IsOpenImmersion U.hom
  etalePiece : Etale D.hom
  overlap : IsPullback i.left j.left U.hom D.hom
  excision : letI := openPiece
             IsIso (Limits.pullback.snd D.hom
               (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι)

attribute [instance] ModificationSquare.openPiece ModificationSquare.etalePiece

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A)

/-- Projection of the curve over a test to the original parameter family,
viewed over the coefficient space. -/
def testCurveMap (T : Over A.left) : (parameterTests X a).obj T ⟶ Over.mk a.left :=
  Over.homMk ((Over.pullback X.hom).map (testProjection A T)).left rfl

/-- Pull back a transition, identifying the twice pulled back group with the
group of the parameter on the test curve. -/
def testTransition {L : Over (family X A).left} (g : L ⟶ (centralizer X J a).X)
    (T : Over A.left) : (Over.pullback (testCurveMap X a T).left).obj L ⟶
      (testCentralizer X J a T).X :=
  (Over.pullback (testCurveMap X a T).left).map g ≫
    (FppfTorsor.groupComparison J.toGrp (testCurveMap X a T)).hom.hom.hom

/-- The modification equation on a test curve for a transition on the original
family. The frame on the étale piece is the translate of the open frame. -/
def IsTestModification (D : ModificationSquare (family X A).left)
    (g : D.K ⟶ (centralizer X J a).X) (T : Over A.left) (P : picardTest X J a T) : Prop :=
  FppfTorsor.IsModification ((Over.pullback (testCurveMap X a T).left).map D.i)
    ((Over.pullback (testCurveMap X a T).left).map D.j) (testTransition X J a g T) P

/-- A system of geometric homomorphisms from a common label group. -/
abbrev GeometricComponentMaps {Y : Scheme.{u}} (F : Geometric Y → AddCommGrpCat.{u+1})
    (M : Type u) [AddCommGroup M] := ∀ p, M →+ F p

/-- The pointwise presentations by the indicated relations. -/
def PresentsGeometricComponents {Y : Scheme.{u}} {F : Geometric Y → AddCommGrpCat.{u+1}}
    {M : Type u} [AddCommGroup M] (q : GeometricComponentMaps F M)
    (N : Y → AddSubgroup M) : Prop :=
  ∀ p, Function.Surjective (q p) ∧ (q p).ker = N (p.s (IsLocalRing.closedPoint p.K))

/-- A single transition for each label yields the prescribed geometric classes
on all geometric parameters. This tests only individual modifications. -/
def GivesGeometricClasses [Smooth J.X.hom] (h : GeometricCentralizersAffine X J a)
    {M : Type u} [AddCommGroup M] (q : GeometricComponentMaps (geometricPicardGroup X J a h) M)
    (D : ModificationSquare (family X A).left) (g : M → (D.K ⟶ (centralizer X J a).X)) : Prop :=
  ∀ (m : M) (p : Geometric A.left) (P : picardTest X J a (Over.mk p.s)),
    IsTestModification X J a D (g m) (Over.mk p.s) P →
    picardClass (testCurve X A (Over.mk p.s)) (testCentralizer X J a (Over.mk p.s)) P = q p m

/-- Interpolation from geometric modifications to the sheaf. The group on
the whole family may be an open subgroup of an affine group. -/
def PicardModificationStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) (A : Over B) (C : Over X.left)
    (J : CommGroupScheme C.left) [Smooth J.X.hom] (a : Parameter X C A)
    (h : GeometricCentralizersAffine X J a)
    (H : GroupScheme (family X A).left) [IsAffineHom H.X.hom]
    (ι : (centralizer X J a).toGrp ⟶ H) [IsOpenImmersion ι.hom.hom.left]
    (M : Type u) [AddCommGroup M] (q : GeometricComponentMaps (geometricPicardGroup X J a h) M)
    (D : ModificationSquare (family X A).left) (g : M → (D.K ⟶ (centralizer X J a).X)),
    GivesGeometricClasses X J a h q D g →
    (∀ m : M, ∃ P : Picard X J a, FppfTorsor.IsModification D.i D.j (g m) P ∧
      ∀ U : A.left.Etale, picardValues X J a h U
        ((FppfTorsor.reindex J.toGrp (testCurveMap X a ((Scheme.Etale.forget A.left).obj U))).obj P)
          = label q U m) ∧
    ∀ (x : A ⟶ X) [GeometricallyConnected (markedGroup X J a x).X.hom],
      Nonempty (RigidifiedRepresentation X J a x) →
      ∀ (N : A.left → AddSubgroup M), OpenRelations N →
        PresentsGeometricComponents q N →
        Realizes (picardFamilies X J a h) q N

end Langlands.Ngo.Hitchin
