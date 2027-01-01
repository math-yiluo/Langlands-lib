import Langlands.Endoscopy.Classification.AubertPinned
import Langlands.Endoscopy.GLTwist
import Langlands.Endoscopy.SimultaneousTransfer.LeviChamber
import Langlands.GroupScheme.GeneralLinearContragredient
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.GroupScheme.InnerAutomorphism

/-! # Split general linear coordinates for the principal twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme GroupScheme.GeneralLinear SimultaneousTransfer
open GaloisPointComparison Shimura.KottwitzDual
open scoped PointInstances
universe u v

/-- Evaluate a geometric matrix on the spectrum of the geometric point
field, then transport its coefficients by the specified field equivalence. -/
def splitMatrix {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
    (e : AlgebraicClosure F ≃ₐ[F] K) (n : ℕ) :
    rationalPoints (geometricGroup (groupScheme (Fin n) (CommRingCat.of F))) →*
      Langlands.GeneralLinear n K :=
  (Matrix.GeneralLinearGroup.map (e.toAlgHom.toRingHom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure F))).hom.hom)).comp
    ((pointsEquiv (Fin n) (CommRingCat.of F) (Over.mk (toAlgebraicClosure F))).toMonoidHom.comp
      (baseChangeBasePointsEquiv (toAlgebraicClosure F)
        (groupScheme (Fin n) (CommRingCat.of F))).toMonoidHom)

/-- Split geometric coordinates intertwine the pinned twist, rational
extension and coefficient action, and identify each standard Levi image. -/
def SplitActionStatement : Prop :=
  ∀ {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
    (e : AlgebraicClosure F ≃ₐ[F] K) (n : ℕ),
    let G := groupScheme (Fin n) (CommRingCat.of F)
    let a := splitMatrix e n
    let b := rationalPointsEquiv n (CommRingCat.of F)
    Function.Bijective a ∧
    (∀ x, a (baseChangeBasePoint (toAlgebraicClosure F) G x) =
      Matrix.GeneralLinearGroup.map (algebraMap F K) (b x)) ∧
    (∀ x, b (rationalPoints.mapEquiv (SplitGL.pinned n F) x) =
      glTwist (1 : F ≃ₐ[F] F) n (one_mul _) (b x)) ∧
    (∀ x, a (rationalPoints.mapEquiv (geometricTwist (SplitGL.pinned n F)) x) =
      glTwist (1 : K ≃ₐ[K] K) n (one_mul _) (a x)) ∧
    (∀ σ x, a (rationalConjugate F (AlgebraicClosure F) G σ x) =
      Matrix.GeneralLinearGroup.map ((e.symm.trans σ).trans e).toAlgHom.toRingHom (a x)) ∧
    ∀ (B : Langlands.GeneralLinear.BlockShape n)
      {M : GroupScheme (Spec (CommRingCat.of F))} (i : M ⟶ G),
      SubgroupFunctor.range i = Dynamic.centralizer (blockShapeCocharacter B (CommRingCat.of F)) →
      ∀ x, x ∈ (rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map i)).range ↔
        a x ∈ B.leviSubgroup K

end Langlands.Endoscopy.Classification.PrincipalCuts
