import Langlands.Endoscopy.Weighted.TorusPositive
import Langlands.Galois.Local.SeparableInertiaDefinitions
import Langlands.LocalField.ResidueNormalization

/-! # Torus Haar normalization by the positive subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u

/-- The fixed subspace of the rational character space for the actual inertia action. -/
def torusInertiaFixed {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T) :
    Submodule ℚ (ℚ ⊗[ℤ] X) :=
  ⨅ σ : LocalGalois.Separable.separableInertia F,
    ((latticeAction e σ.val).baseChange ℚ).eqLocus LinearMap.id

/-- The prescribed mass of the positive subgroup in the reduction normalization. -/
def reductionMass {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T) : ℝ≥0 :=
  (LocalField.residueCardinality F : ℝ≥0) ^ (-(Module.finrank ℚ (torusInertiaFixed e) : ℝ) / 2)

/-- Haar measure with the prescribed reduction mass at the positive subgroup. -/
def ReductionHaar {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) (mu : pointMeasure T) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  mu.IsHaarMeasure ∧ mu (torusPositive T hT : Set (rationalPoints T.toGrp)) = ↑(reductionMass e)

/-- Existence, uniqueness and conversion to the normalization at a larger compact subgroup,
including the maximal compact subgroup of the torus. -/
def ReductionHaarStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  let P := torusPositive T hT
  let K := Plancherel.rationalCommonNormKernel T.toGrp
  0 < reductionMass e ∧ (∃! mu : pointMeasure T, ReductionHaar e hT mu) ∧
    IsCompact (K : Set (rationalPoints T.toGrp)) ∧ P ≤ K ∧
    ∀ V : Subgroup (rationalPoints T.toGrp), IsCompact (V : Set (rationalPoints T.toGrp)) →
      V ≤ K ∧ (P ≤ V → 0 < P.relIndex V ∧
        ∀ mu : pointMeasure T, ReductionHaar e hT mu →
          mu (V : Set (rationalPoints T.toGrp)) = (P.relIndex V : ℝ≥0∞) * ↑(reductionMass e))

end Langlands.Endoscopy.Weighted
