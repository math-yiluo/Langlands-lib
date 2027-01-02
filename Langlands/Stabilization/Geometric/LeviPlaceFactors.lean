import Langlands.Stabilization.Geometric.LeviPlaceSample
import Langlands.Stabilization.Geometric.LeviPlaceIwasawa
import Langlands.Stabilization.Geometric.LeviPlaceDisplacement
import Langlands.Stabilization.Geometric.LeviPlaceCentralizer
import Langlands.Stabilization.Geometric.ParabolicDisplacement

/-! # The three measure factors for local Levi induction -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.HaarModulus
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction LeviInduction.Integration OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_locallyCompact place_secondCountable partTopology pointSigma pointSigma_borel
  GlobalLeviEmbedding.RationalParabolic.affine_radical
  GlobalLeviEmbedding.RationalParabolic.finiteType_radical

namespace LeviInduction.PlaceIntegral
variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V)
    (i : I.M.G.Index) (s : A.V)
    (x : ((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index i)).points)

/-- Conjugation by the inverse of the image point, its displacement volume, the
ambient Iwasawa scale and the scale on the full centralizer. -/
def FactorData (α : PlaceGroupPoints F (D.R i).U s.val ≃ₜ* PlaceGroupPoints F (D.R i).U s.val)
    (J a b : ℝ≥0) : Prop :=
  let j := rationalPoints.map (I.embedding.atComponent i s.val)
  let p : I.M.V := ⟨s.val,I.places.symm ▸ s.property⟩
  let m := (I.M.G.localization s.val).index i
  let g := (A.G.localization s.val).index (I.embedding.index i)
  (∀ u, (D.R i).placeRadical s.val (α u) = (j x)⁻¹ * (D.R i).placeRadical s.val u * j x) ∧
  DisplacementVolume α J ∧
  (D.K i).Scale s (P.ambient p m) (D.du i s) (Q.ambient s g) a ∧
  0 < b ∧ (P.image p m x).map j = (b : ℝ≥0∞) • Q.image s g (j x)

/-- The modulus uses forward conjugation, the inverse of the action
used for displacement. -/
def NormalizedFactor (t : ℝ≥0) : Prop :=
  ∃ α J a b, D.FactorData P Q i s x α J a b ∧
    t = NNReal.sqrt (mulEquivHaarChar α.symm) * (J * a / b)

end LeviInduction.PlaceIntegral

/-- At a strongly regular image these factors compute the entire local
measure. The normalized value characterizes the single-set test. -/
def LeviPlaceFactorsStatement : Prop :=
  LeviPlaceIwasawaStatement.{u} → RationalRadicalConjugationStatement.{u} →
  StronglyRegularRadicalStatement.{u} → RadicalDisplacementStatement.{u} →
  LeviPlaceDisplacementStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviPlaceCentralizerStatement.{u} → OrbitalIwasawaStatement.{u} →
  ParabolicDisplacementStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V)
    (i : I.M.G.Index) (s : A.V)
    (x : ((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index i)).points),
    let y := rationalPoints.map (I.embedding.atComponent i s.val) x
    ((A.G.localGroup s.val).component ((A.G.localization s.val).index (I.embedding.index i))).StronglyRegular y →
    ∀ (l : QuotientMeasure x) (k : QuotientMeasure y),
      P.LocalAt ⟨s.val,I.places.symm ▸ s.property⟩ ((I.M.G.localization s.val).index i) l →
      Q.LocalAt s ((A.G.localization s.val).index (I.embedding.index i)) k →
      (∀ α J a b, D.FactorData P Q i s x α J a b →
        D.localMeasure i s l.image = (↑(J * a / b) : ℝ≥0∞) • k.image) ∧
      (∃! t, D.NormalizedFactor P Q i s x t) ∧
      ∀ t, D.Sample P Q i s x y t ↔ D.NormalizedFactor P Q i s x t

end Langlands.Stabilization.Geometric
