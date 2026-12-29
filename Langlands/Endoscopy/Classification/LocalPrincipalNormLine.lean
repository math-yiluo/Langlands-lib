import Langlands.Endoscopy.Classification.LocalPrincipalMotion
import Langlands.Endoscopy.SimultaneousTransfer.LeviStrong

/-! # Geometric motion from aligned Levi norm charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u

/-- A central ray defined by a cocharacter of the twisted Levi, paired on the
Levi norm torus, gives geometric motion away from finitely many parameters.
Chamber comparison is needed only in the direction from target to source. -/
def NormLineStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H M K : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom] [IsAffineHom K.X.hom]
    {α : G ≅ G} {β : M ≅ M} (N : NormData α (Iso.refl H)) (n : NormData β (Iso.refl K))
    (E : Auxiliary (Iso.refl H) (Iso.refl H)) (L : LeviCoordinates α β)
    (Q : LeviCoordinates (Iso.refl H) (Iso.refl K))
    (X : Set (rationalPoints (geometricGroup M))) (Y : Set (rationalPoints (geometricGroup K)))
    (z : Fˣ → rationalPoints M) (w : Fˣ → rationalPoints K) (t : Fˣ),
    (∀ y, E.project y = y) → N.GaloisStable → LeviMatching.Forward L Q N n →
    Q.GeometricChamber Y →
    (∀ s, n.chart.targetT (n.chart.ξPoints s) * n.chart.e' ∈ Y →
      n.chart.sourceT s * n.chart.e ∈ X) →
    (∀ a, baseChangeBasePoint (toAlgebraicClosure F) K (w a) ∈
      Subgroup.center (rationalPoints (geometricGroup K))) →
    (∀ a, ∃ s, n.chart.sourceT s = baseChangeBasePoint (toAlgebraicClosure F) M (z a) ∧
      n.chart.targetT (n.chart.ξPoints s) = baseChangeBasePoint (toAlgebraicClosure F) K (w a)) →
    (∃ χ, L.Defines χ ∧ ∀ a,
      L.geometricGroupMap (baseChangeBasePoint (toAlgebraicClosure F) M (z a)) =
        rationalPoints.map (Dynamic.baseChangeCocharacter (toAlgebraicClosure F) χ)
          ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of (AlgebraicClosure F))))).symm
            (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom a))) →
    NormLine N E L Q X Y z w t

end Langlands.Endoscopy.Classification.PrincipalCuts
