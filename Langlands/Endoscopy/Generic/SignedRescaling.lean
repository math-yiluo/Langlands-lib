import Langlands.Endoscopy.Generic.SignedCentralizerMass
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # A common centralizer normalization for signed transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace TraceFormula QuotientIntegration BaseChange
open scoped NNReal
universe h b r u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Change the centralizer measure and transfer coefficient by the same
scalar, and change the quotient measure by its reciprocal. -/
def rescaleTwisted {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {I : Type b}
    (D : TwistedTransferDatum.{0,b,r} G θ I) (a : G → ℝ≥0) :
    TwistedTransferDatum.{0,b,r} G θ I :=
  { D with
    factor := fun γ y => (a y : ℂ) * D.factor γ y
    centralizerMeasure := fun y => a y • D.centralizerMeasure y
    quotientMeasure := fun y => (a y)⁻¹ • D.quotientMeasure y }

set_option maxHeartbeats 1200000 in
/-- One rescaling per source element prescribes the same positive local mass
at every regular lift with an existing positive mass, preserving transfer. -/
def SignedRescalingStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [MulAction H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear n E)
    (i : T →ₗ[F] Matrix (Fin n) (Fin n) E) (e : OpenPartialHomeomorph T H)
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T) (d : T → T →ₗ[F] T),
    (∀ g, glTwist σ n hσ g = g ↔ ∃ j, ι j = g) → Function.Injective i →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    0 ∈ e.source → (∀ v ∈ e.source, (ι (e v)).val = exp (i v)) →
    β.Nondegenerate → (∀ y z, β y z = signedTraceForm F E n (i y) (i z)) →
    (∀ y w, i (d y w) = i y * i w - i w * i y) →
    let G := GeneralLinear n E
    let θ := glTwist σ n hσ
    ∀ [MeasurableSpace G] [BorelSpace G] {I : Type b}
      (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I) (μ : Measure G) (c : ℝ),
      D.IsNormalized μ → 0 < c → ∃ a : G → ℝ≥0, (∀ y, 0 < a y) ∧
        let D' := rescaleTwisted D a
        D'.IsNormalized μ ∧
        (∀ {X : Type u} [AddCommGroup X] [Module ℂ X] (SO : I → X →ₗ[ℂ] ℂ)
          (f : G → ℂ) (h : X), D'.Matches SO f h ↔ D.Matches SO f h) ∧
        ∀ (y p : G) (t : Fˣ) (x : T) (m : ℝ), t • x ∈ e.source → (i x).charpoly.Separable →
          p⁻¹ * y * θ p = ι (e (t • x)) → 0 < m →
          SignedCentralizerMass (D.centralizerMeasure y) ι e ψ β p (d x) m →
          (a y : ℝ) * m = c ∧
          (∀ b, SignedCentralizerMass (D'.centralizerMeasure y) ι e ψ β p (d x) b ↔ b = c) ∧
          ∀ (γ : I) (τ : ℝ) (R : ℂ),
            D'.factor γ y = (τ : ℂ) * (c : ℂ) * R ↔ D.factor γ y = (τ : ℂ) * (m : ℂ) * R

end Langlands.Endoscopy.Generic
