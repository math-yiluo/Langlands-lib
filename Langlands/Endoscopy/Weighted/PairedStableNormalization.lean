import Langlands.Endoscopy.Weighted.PairedReductionHaar
import Langlands.Endoscopy.Weighted.TorusLieMeasure

/-! # Paired centralizer normalization for stable weighted Lie sums -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v w i j k s t

/-- A stable subtraction with a common centralizer torus at all nodes and classes. -/
structure TorusLieTower {F : Type u} [Field F] [TopologicalSpace F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] where
  Index : Type s
  tower : StableTower.{s,t} Index
  data : Index → LieSumData.{u,v,w,i,j,k} F
  hausdorff : ∀ x, T2Space (data x).G
  regular : ∀ x, (data x).dg.Regular
  right : ∀ x, (data x).dg.IsMulRightInvariant
  ident : ∀ x, (data x).TorusIdentifications T

/-- A vector of stable values computed with the stated torus measure throughout. -/
def TorusLieTower.Evaluates {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (D : TorusLieTower T) (dt : pointMeasure T) (z : D.Index → ℂ) : Prop :=
  ∃ m : ∀ x, (D.data x).Measures,
    (∀ x, LieSumData.InducedByTorus (D.ident x) dt (m x)) ∧
    ∀ x, z x = LieSumData.stableValue D.tower D.data m x

/-- On both sides the reduction measures give a reference vector of stable values.
Any matching pair rescales these vectors by one common inverse factor. -/
def PairedStableNormalizationStatement {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (D : TorusLieTower T) (E : TorusLieTower U) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  letI : MeasurableSpace (rationalPoints U.toGrp) := borel (rationalPoints U.toGrp)
  GoodPrime ψ (ringChar 𝓀[F]) → CompatibleTori ψ e d →
    (∀ dt : pointMeasure T, dt.IsHaarMeasure → ∃! z, D.Evaluates dt z) ∧
    (∀ du : pointMeasure U, du.IsHaarMeasure → ∃! z, E.Evaluates du z) ∧
    ∃ (dt₀ : pointMeasure T) (du₀ : pointMeasure U) (z₀ : D.Index → ℂ) (y₀ : E.Index → ℂ),
      ReductionHaar e hT dt₀ ∧ ReductionHaar d hU du₀ ∧ PairedHaar ψ e d dt₀ du₀ ∧
      D.Evaluates dt₀ z₀ ∧ E.Evaluates du₀ y₀ ∧
      ∀ (dt : pointMeasure T) (du : pointMeasure U) (z : D.Index → ℂ) (y : E.Index → ℂ),
        PairedHaar ψ e d dt du → D.Evaluates dt z → E.Evaluates du y →
        ∃ a : ℝ≥0, 0 < a ∧ dt = a • dt₀ ∧ du = a • du₀ ∧
          (∀ x, z x = (a : ℂ)⁻¹ * z₀ x) ∧ (∀ x, y x = (a : ℂ)⁻¹ * y₀ x) ∧
          ∀ x x' (C : ℂ), z x = C * y x' ↔ z₀ x = C * y₀ x'

end Langlands.Endoscopy.Weighted
