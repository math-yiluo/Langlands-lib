import Mathlib.FieldTheory.Separable
import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.DiscriminantMassStatement
import Langlands.Endoscopy.Generic.RowChecks

/-! # Numerical comparison of semisimple signed orbital rows -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation NormedSpace MulAction
open scoped _root_.Topology Classical
universe h i₀

set_option maxHeartbeats 900000 in
/-- For signed orbital rows with separable annihilators, all orbits are closed,
positive self-dual mass coefficients exist and the indicator checks amount to
cancellation on each orbit after dividing by the respective mass coefficients. -/
def SignedFrameChecksStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E]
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
    ∀ {I : Type i₀} [Fintype I] (R : I → OrbitRow ν T) (a : I → ℂ),
      let W := Σ j, Fin (R j).count
      let A : W → OrbitTerm ν T := fun w => (R w.1).term w.2
      let p := fun w => orbit H (A w).x
      (∀ w, ∃ P : Polynomial F, P.Separable ∧ Polynomial.aeval (i (A w).x) P = 0) →
      (∀ w, IsClosed (p w)) ∧
      (∀ w, ∃ b : ℝ, 0 < b ∧ (A w).SelfDualMass ψ β e (d (A w).x) (b : ℂ)) ∧
      ∀ r : W → ℂ, (∀ w, r w ≠ 0) → (∀ w, (A w).SelfDualMass ψ β e (d (A w).x) (r w)) →
        (RowChecks R a ↔ ∀ v, ∑ w with p w = p v, a w.1 * (A w).weight / r w = 0)

end Langlands.Endoscopy.Generic
