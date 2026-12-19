import Langlands.Endoscopy.Weighted.ReductionHaar
import Langlands.Endoscopy.Weighted.StableMeasure

/-! # Torus measures on the rational classes of a weighted Lie sum -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v w i j k

/-- Identify a common centralizer torus with each rational stabilizer. -/
abbrev LieSumData.TorusIdentifications {F : Type u} [Field F] [TopologicalSpace F]
    (D : LieSumData F) (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  ∀ c : D.C, rationalPoints T.toGrp ≃ₜ* stabilizer D.G (D.point c)

/-- The entire family of stabilizer measures is transported from one torus measure. -/
def LieSumData.InducedByTorus {F : Type u} [Field F] [TopologicalSpace F]
    {D : LieSumData F} {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (f : D.TorusIdentifications T) (dt : pointMeasure T) (m : D.Measures) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  ∀ c, m.dt c = dt.map (f c)

/-- Existence and uniqueness including the compatible quotient measures, the positive
subgroup test for reduction normalization, and scaling for arbitrary Haar measures. -/
def TorusLieMeasureStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LieSumData.{u,v,w,i,j,k} F) [T2Space D.G]
    [D.dg.Regular] [D.dg.IsMulRightInvariant]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) (f : D.TorusIdentifications T) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  let P : Set (rationalPoints T.toGrp) := torusPositive T hT
  (∀ dt : pointMeasure T, dt.IsHaarMeasure → ∃! m : D.Measures, LieSumData.InducedByTorus f dt m) ∧
    (∀ dt : pointMeasure T, ReductionHaar e hT dt → ∀ m : D.Measures,
      LieSumData.InducedByTorus f dt m ↔ ∀ c, m.dt c ((f c).symm ⁻¹' P) = ↑(reductionMass e)) ∧
    ∀ (a : ℝ≥0), 0 < a → ∀ (dt : pointMeasure T) (m n : D.Measures),
      LieSumData.InducedByTorus f dt m → LieSumData.InducedByTorus f (a • dt) n →
      (∀ c, n.dt c = a • m.dt c) ∧ ∀ c, n.ν c = a⁻¹ • m.ν c

end Langlands.Endoscopy.Weighted
