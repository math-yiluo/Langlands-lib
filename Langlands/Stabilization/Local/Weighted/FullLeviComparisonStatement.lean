import Langlands.Stabilization.Local.Weighted.FullLeviComparison
import Langlands.Stabilization.Local.Weighted.SourceStability

/-! # The full Levi case of stability and weighted endoscopic comparison -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Weighted

universe u v w

/-- MW II.1.6, II.1.10 and II.1.16 with the whole ambient group as Levi.
The last implication uses surjectivity on geometric distributions. -/
def FullLeviComparisonLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    (let φ := fun i : Empty => (i.elim : X.tests.Test →ₗ[ℂ] X.tests.Q)
     let I := fun i : Empty => (i.elim : Dist X.tests →ₗ[ℂ] Dist X.tests)
     ∃ h, equivariantWeighted (sourceChart X) (L := fun _ => X.tests) (fullLeviJ X) φ I h =
       LinearMap.id) ∧
    fullLeviStable X = LinearMap.id ∧
    (∀ R : StableSource X, MeasuredStability X X R (stableSourceGeom X R) (fullLeviStable X)) ∧
    ∀ {W : Type w} [Group W] [TopologicalSpace W] {Idx : Type v} [Fintype Idx]
      (E : Idx → LocalWeightedDatum X W),
      (∀ i, (E i).datum.IsElliptic ∧ matrixCenterIndex (E i).datum ≠ 0) →
      let A := fun i => (E i).entry
      let U : ∀ i, Submodule ℂ (Dist (A i).target) := fun i => stableGeom (E i).Y
      let T := leviTransferSum A U
      let J := endoscopicIntegral A U (fun i => fullLeviTerm (E i))
      (∀ i, fullLeviTerm (E i) = (E i).transfer.dualMap) ∧
      (∀ d, J (T d) = T d) ∧
      (sourceGeom X ≤ LinearMap.range T → MeasuredAgreement X X (sourceGeom X) J LinearMap.id)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.FullLeviComparisonLaws
