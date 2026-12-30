import Langlands.Stabilization.Local.WeightedPadic.RationalDescent

/-! # Modulus of the composite twisted parabolic -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
/-- Product coordinates, Haar compatibility and square-root factors for a composite. -/
def CompositeRadicalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
    {P : SourceLevi X N} {L : SourceLevi X M} {Q : SourceLevi M N},
    SameComposite P L Q → RadicalProduct P L Q →
      (∃ c : (Q.L.chart.U × L.L.chart.U) ≃ₜ P.L.chart.U,
        (∀ v u, (c (v,u)).val = L.L.chart.i v.val * u.val) ∧
        ((Q.L.chart.du.prod L.L.chart.du).map c).IsHaarMeasure ∧
        ∀ n v u, P.L.chart.adU n (c (v,u)) =
          c (Q.L.chart.adU n v, L.L.chart.adU (Q.L.chart.j n) u)) ∧
      (∀ u : Q.L.chart.U, L.L.chart.root u.val = L.L.chart.root 1) ∧
      ∀ n, P.L.chart.root n = L.L.chart.root (Q.L.chart.j n) * Q.L.chart.root n

#check CompositeRadicalStatement

end Langlands.Stabilization.Local.WeightedPadic
