import Mathlib.FieldTheory.Separable
import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.DiscriminantMassStatement
import Langlands.Endoscopy.Generic.RowChecks
import Langlands.TraceFormula.TwistedOrbital

/-! # Numerical comparison at the signed end of transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace MulAction TraceFormula
open scoped _root_.Topology Classical
universe h i₀

set_option maxHeartbeats 1100000 in
/-- For a transfer row with separable twisted norms, the indicator comparison
with self-dually normalized semisimple rows is exactly a finite weight identity
at each rational orbit. -/
def SignedNormChecksStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T] [ContinuousSMul H T]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear n E)
    (i : T →ₗ[F] Matrix (Fin n) (Fin n) E) (e : OpenPartialHomeomorph T H)
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T) (d : T → T →ₗ[F] T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ n hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ n v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (ι (e y)).val = exp (i y)) →
    β.Nondegenerate → (∀ y z, β y z = signedTraceForm F E n (i y) (i z)) →
    (∀ y z, i (d y z) = i y * i z - i z * i y) →
    ∀ (R : OrbitRow ν T) (t : Fˣ),
      let θ := glTwist σ n hσ
      (∀ k, let v := t • (R.term k).x
        v ∈ e.source ∧ ∃ y, IsSeparable E (y * θ y).val ∧
          IsTwistedConjugate ⊤ θ.toMonoidHom y (ι (e v))) →
      (∀ k, IsClosed (orbit H (R.term k).x)) ∧
      (∃ b : Fin R.count → ℝ, ∀ k, 0 < b k ∧
        (R.term k).SelfDualMass ψ β e (d (R.term k).x) (b k : ℂ)) ∧
      ∀ (r : Fin R.count → ℂ), (∀ k, r k ≠ 0) →
        (∀ k, (R.term k).SelfDualMass ψ β e (d (R.term k).x) (r k)) →
        ∀ {I : Type i₀} [Fintype I] (A : I → OrbitRow ν T) (a : I → ℂ),
          (∀ j k, IsSeparable E (i ((A j).term k).x) ∧
            ((A j).term k).SelfDualMass ψ β e (d ((A j).term k).x) 1) →
          (RowChecks (Sum.elim (fun _ : Unit => R) A) (Sum.elim (fun _ => 1) (-a)) ↔
            ∀ z : T, (∑ k with z ∈ orbit H (R.term k).x, (R.term k).weight / r k) =
              ∑ j, a j * ∑ k with z ∈ orbit H ((A j).term k).x, ((A j).term k).weight)

end Langlands.Endoscopy.Generic
