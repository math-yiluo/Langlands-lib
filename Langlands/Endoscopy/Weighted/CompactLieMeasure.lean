import Langlands.Endoscopy.Weighted.LocalOrbit
import Langlands.Endoscopy.Weighted.PairedStableNormalization

/-! # Compact and reduction normalizations of Lie sums -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- Changing from mass one on each largest compact stabilizer subgroup to
reduction Haar measure multiplies the stabilizer measures by the compact
volume and the quotient measures by its inverse. -/
def CompactLieMeasureStatement {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LieSumData F) [T2Space D.G]
    [D.dg.Regular] [D.dg.IsMulRightInvariant]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) (f : D.TorusIdentifications T) : Prop :=
  let h := ((torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) : ℝ≥0) *
    reductionMass e
  0 < h ∧ (∃! m : D.Measures, m.Standard) ∧
  ∀ (dt : pointMeasure T), ReductionHaar e hT dt →
    (∀ m : D.Measures, m.Standard ↔ LieSumData.InducedByTorus f (h⁻¹ • dt) m) ∧
    ∀ m n : D.Measures, m.Standard → LieSumData.InducedByTorus f dt n →
      (∀ c, n.dt c = h • m.dt c) ∧
      (∀ c, n.ν c = h⁻¹ • m.ν c) ∧
      (∀ (a : ℝ≥0), 0 < a → ∀ c, D.facetTerm m a h c = D.unitTerm n c) ∧
      ∀ w, D.value n w = (h : ℂ)⁻¹ * D.value m w

end Langlands.Endoscopy.Weighted
