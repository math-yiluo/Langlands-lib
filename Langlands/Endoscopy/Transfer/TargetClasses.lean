import Langlands.Endoscopy.Transfer.ExponentialOrbital
import Langlands.Endoscopy.Tempered.SmallStableStatement
import Langlands.Endoscopy.Tempered.StableDiscriminantStatement

/-! # Simultaneous target representatives for ordinary exponential transfer -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme SimultaneousTransfer Weighted Weighted.RationalLie
open scoped SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie Weighted.RationalLie
attribute [local instance] actualDescentLieTop
universe u

/-- Geometric target data for one row in exponential coordinates. -/
structure TargetClasses {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : Stable E)
    (M : Chart θ) (B : Lift S M) (p : Regular φ) (y : M.U) where
  T : LieKernel.Orbits H (LieKernel.stable H (AlgebraicClosure F) y.val)
  tgt : Fin T.n ≃ ↥(S.representatives p).reps
  tgt_mem : ∀ j, T.point j ∈ M.U
  tgt_exp : ∀ j, (M.exp ⟨T.point j, tgt_mem j⟩).val = E.project (tgt j).val.val
  tgt_lift : ∀ j, (tgt j).val.val ∈ B.W
  tgt_reg : ∀ j, LieKernel.Regular H (T.point j)
  tgt_full : ∀ j, neutralPoints (S.projection (tgt j).val).i =
    (rationalTwist θ).centralizer (E.project (tgt j).val.val)
  tgt_det : ∀ j, lieDiscriminantFactor F (T.point j) = lieDiscriminantFactor F y.val
  nonzero : lieDiscriminantFactor F y.val ≠ 0

/-- A single auxiliary lift and neighborhood work for all strong rows with
regular geometric Lie class, independently of the source norm datum. -/
def TargetClassesStatement : Prop :=
  Tempered.GeometricChartStatement.{u} → Tempered.SmallStableStatement.{u} →
  Tempered.StableDiscriminantStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : Stable E),
    θ = Iso.refl H → φ = Iso.refl J →
    ∃ (M : Chart θ) (B : Lift S M) (V : Set (rationalPoints J)), V ∈ 𝓝 1 ∧ V ⊆ B.W ∧
      ∀ p : Regular φ, p.val ∈ V → ∃ y : M.U, (M.exp y).val = E.project p.val ∧
        ((∀ z ∈ LieKernel.stable H (AlgebraicClosure F) y.val, LieKernel.Regular H z) →
        ∀ {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
          {α : G ≅ G} (N : NormData α θ), N.Strong (E.project p.val) →
            Nonempty (TargetClasses S M B p y))

end Langlands.Endoscopy.Transfer.Exponential
