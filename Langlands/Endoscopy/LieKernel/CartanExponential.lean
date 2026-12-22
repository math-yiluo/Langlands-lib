import Langlands.Endoscopy.LieKernel.Analysis

/-! # Haar measures in the exponential chart of a regular centralizer -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- On a regular centralizer either Haar measure determines the other via the exponential.
The mass identities are homogeneous in the two measures. -/
def CartanExponentialExistsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : Space G), Regular G x →
    (∀ dt : Measure (torus G x), dt.IsHaarMeasure →
      ∃! dV : Measure (Cartan G x), dV.IsAddHaarMeasure ∧ CartanExponential G x dV dt) ∧
    (∀ dV : Measure (Cartan G x), dV.IsAddHaarMeasure →
      ∃! dt : Measure (torus G x), dt.IsHaarMeasure ∧ CartanExponential G x dV dt) ∧
    (∀ (dV : Measure (Cartan G x)) (dt : Measure (torus G x)), CartanExponential G x dV dt →
      ∀ c : ENNReal, CartanExponential G x (c • dV) (c • dt))

end Langlands.Endoscopy.LieKernel
