import Langlands.Stabilization.Geometric.MWWeightedTransport
import Langlands.Analysis.Local.QuotientMeasure
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Haar normalizations of the weighted rows on the added places -/

noncomputable section

open AlgebraicGeometry MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj Classical ENNReal
open Langlands.Global Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.QuotientIntegration

namespace Langlands.Stabilization

open Descent.GeometricCoefficients.Input Langlands.Stabilization.Geometric Geometric.WeightedOrbital

namespace Descent.GeometricCoefficients.Input.Units

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F} (U : Units v)

abbrev pointTopology : TopologicalSpace (rationalPoints U.G) :=
  haveI := U.D.hp.isConnectedReductive.isAffineHom
  haveI := isAffine_of_isAffineHom U.G.X.hom
  rationalPointTopology (AtPlace F (.inr v)) U.G.X

theorem pointGroup : letI := U.pointTopology; IsTopologicalGroup (rationalPoints U.G) := by
  have := U.D.hp.isConnectedReductive.isAffineHom
  have := isAffine_of_isAffineHom U.G.X.hom
  have := U.D.hp.isConnectedReductive.smooth
  exact rationalPoint_isTopologicalGroup (AtPlace F (.inr v)) U.G

theorem pointCountable :
    letI := U.pointTopology; SecondCountableTopology (rationalPoints U.G) := by
  have := U.D.hp.isConnectedReductive.isAffineHom
  have := isAffine_of_isAffineHom U.G.X.hom
  have := U.D.hp.isConnectedReductive.smooth
  let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  have : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  exact rationalPoint_secondCountableTopology (AtPlace F (.inr v)) U.G

end Descent.GeometricCoefficients.Input.Units

/-- Each quotient measure satisfies its own integration formula. The scalar
`c` specifies the reciprocal Haar mass of the stabilizer's unit. -/
def Geometric.WeightedOrbital.Row.WeilNormalized
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (R : Row G) (dg : Measure G) (K : Set G) (c : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (LeftQuotient R.H) := R.measurable
  IsClosed (R.H : Set G) ∧ ∃ _ : BorelSpace (LeftQuotient R.H),
    ∃ dh : Measure R.H, dh.IsHaarMeasure ∧ ∃ _ : dh.IsMulRightInvariant,
      dh (Subtype.val ⁻¹' K) * c = 1 ∧ IsCompatible R.H dg dh R.measure

/-- The product of adjoint actions preserves the ambient measure. For
compatible Weil measures the stabilizer normalizations suffice to
construct the quotient part of `Row.Transport`. -/
def MWQuotientTransportStatement : Prop :=
  HarmonicAnalysis.AdjointInnerHaarStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    (U : ∀ v : ↥(added V W), Units v.val),
    letI _top (v : ↥(added V W)) := (U v).pointTopology
    letI _ms (v : ↥(added V W)) := (U v).D.measurable
    haveI _tg (v : ↥(added V W)) := (U v).pointGroup
    haveI _sc (v : ↥(added V W)) := (U v).pointCountable
    haveI _bs (v : ↥(added V W)) : BorelSpace (rationalPoints (U v).G) := (U v).D.borel
    let dg := Measure.pi (fun v => (U v).D.dg)
    MeasurePreserving (tupleAction U) dg dg ∧
    ((∀ v, (U v).Carries ∧ (U v).OpenTarget) →
    ∀ (R S : Row (PointTuple U)) (c : ℝ≥0∞),
      R.WeilNormalized dg {x | ∀ v, x v ∈ (U v).K} c →
      S.WeilNormalized dg {x | ∀ v, x v ∈ (U v).K'} c →
      (∀ x, tupleAction U x ∈ S.H ↔ x ∈ R.H) →
      S.element = tupleAction U R.element → S.disc = R.disc →
      (∀ x, S.weight (S.proj (tupleAction U x)) = R.weight (R.proj x)) →
      Nonempty (R.Transport S (tupleAction U)))

end Langlands.Stabilization
