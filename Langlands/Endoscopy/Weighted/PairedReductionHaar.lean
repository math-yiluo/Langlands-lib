import Langlands.Endoscopy.Weighted.ReductionHaar

/-! # Matching of the torus reduction measures in a nonstandard pair -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u

/-- A representative of the isogeny identifies the two positive subgroups.
Matching of Haar measures is tested by their masses on those subgroups.
The two reduction measures match, and every other matching pair is obtained
by scaling both of them by the same positive scalar. -/
def PairedReductionHaarStatement {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) : Prop :=
  letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  letI : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  letI : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  letI : MeasurableSpace (rationalPoints U.toGrp) := borel (rationalPoints U.toGrp)
  let P : Set (rationalPoints T.toGrp) := torusPositive T hT
  let Q : Set (rationalPoints U.toGrp) := torusPositive U hU
  GoodPrime ψ (ringChar 𝓀[F]) → CompatibleTori ψ e d →
    Module.finrank ℚ (torusInertiaFixed e) = Module.finrank ℚ (torusInertiaFixed d) ∧
    reductionMass e = reductionMass d ∧
    (∃ (n : ℕ) (f : T ⟶ U), (ringChar 𝓀[F]).Coprime n ∧ RepresentsMultiple e d ψ.pull n f ∧
      Set.BijOn (rationalPoints.map (CommGroupScheme.groupHom f)) P Q) ∧
    (∀ (mu : pointMeasure T) (nu : pointMeasure U), PairedHaar ψ e d mu nu ↔
      mu.IsHaarMeasure ∧ nu.IsHaarMeasure ∧ mu P = nu Q) ∧
    ∀ (mu₀ : pointMeasure T) (nu₀ : pointMeasure U), ReductionHaar e hT mu₀ →
      ReductionHaar d hU nu₀ → PairedHaar ψ e d mu₀ nu₀ ∧
        ∀ (mu : pointMeasure T) (nu : pointMeasure U), PairedHaar ψ e d mu nu →
          ∃ c : ℝ≥0, 0 < c ∧ mu = c • mu₀ ∧ nu = c • nu₀

end Langlands.Endoscopy.Weighted
