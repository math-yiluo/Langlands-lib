import Langlands.Endoscopy.LieKernel.Analysis

/-! # Local integrability of logarithmic discriminant weights -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

open Classical in
/-- Logarithmic powers on the regular locus are locally integrable on Cartans.
In the ambient Lie algebra the inverse half-discriminant may also be inserted. -/
def DiscriminantIntegrabilityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ n : ℕ,
      let weight := fun x : Space G =>
        if Regular G x then
          max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F x))) ^ n
        else 0
      (∀ dX : Measure (Space G), dX.IsAddHaarMeasure → ∀ C : Set (Space G), IsCompact C →
        IntegrableOn (fun x => weight x / lieDiscriminantFactor F x) C dX) ∧
      ∀ y : Space G, Regular G y → ∀ dZ : Measure (Cartan G y), dZ.IsAddHaarMeasure →
        ∀ L : Set (Cartan G y), IsCompact L → IntegrableOn (fun z => weight z.val) L dZ

end Langlands.Endoscopy.LieKernel
