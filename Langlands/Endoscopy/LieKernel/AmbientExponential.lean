import Langlands.Endoscopy.LieKernel.Analysis

/-! # Local comparison of additive and group Haar measures by exponentiation -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- The ambient Haar scale relative to any additive Haar measure on the Lie algebra. -/
def AmbientExponentialExistsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (dg : Ambient G) (dX : Measure (Space G)), dX.IsAddHaarMeasure →
      ∃! a : ℝ, 0 < a ∧ AmbientExponential G (ENNReal.ofReal a • dX) dg.val

end Langlands.Endoscopy.LieKernel
