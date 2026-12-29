import Langlands.Endoscopy.Transfer.UnitLemma.Datum

/-! # Projection of the auxiliary hyperspecial level -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer Spherical
open scoped SimultaneousTransfer.PointInstances
universe u

/-- Exactness of the integral extension gives surjectivity on levels,
the exact intersection with the central kernel and the saturated support. -/
def AuxiliaryLevelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} {S : Stable E}
    {V : AuxiliaryLevel S} (M : TargetHyperspecial V),
    IsClosedSubgroup M.includeCenter.hom →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range M.includeCenter.hom) M.project.hom →
    let K : Set (rationalPoints H) := M.endoscopic.integralPoints
    E.project '' (V.L : Set (rationalPoints J)) = K ∧
    (∀ z, E.includeCenter z ∈ V.L ↔ z ∈ M.center.integralPoints) ∧
    (∀ z ∈ M.center.integralPoints, S.χ z = 1) ∧
    ∀ (A : Actions V) (x : rationalPoints J), A.unit.val x ≠ 0 ↔ E.project x ∈ K

end Langlands.Endoscopy.Transfer.UnitLemma
