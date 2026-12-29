import Langlands.Stabilization.Local.Weighted.EquisingularComparison
import Langlands.Stabilization.Local.Weighted.EquisingularNeighborhoodStatement

/-! # The radical determinant on the support of a geometric distribution -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- The field-valued determinant before normalization by the modulus. -/
def radicalDet {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    (y : rationalPoints M.G) : F :=
  LinearMap.det (1 - Lie.targetMapLinear (L.L.action y).hom F)

def RadicalSupportLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M),
    let d := radicalDet L
    let B := rationalTwist M.α
    Continuous d ∧
    (∀ y, d y ≠ 0 ↔ 0 < L.L.jac y) ∧
    (∀ x y, d (B.conj x y) = d y) ∧
    (∀ s u, u ∈ B.centralizer s → unipotentPoint u → d (B.left u s) = d s) ∧
    (∀ p : L.L.regular, d p.val.val ≠ 0) ∧
    (∀ O, FiniteOrbits B O → d '' closure O = d '' O ∧ (d '' O).Finite) ∧
    ∀ O, EquisingularClass L false O → ∀ p ∈ O,
      d p ≠ 0 ∧ ∀ y ∈ closure (overSemisimple M.α O), d y = d p

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RadicalSupportLaws
