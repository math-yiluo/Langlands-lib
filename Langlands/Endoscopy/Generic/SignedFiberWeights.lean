import Mathlib.FieldTheory.Separable
import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.DiscriminantMassStatement
import Langlands.Endoscopy.Generic.RowChecks
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Endoscopy.Generic.TwistedChartTransfer
import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # Signed transfer weights from centralizer volumes -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace MulAction TraceFormula
  QuotientIntegration QuasiSplitUnitary BaseChange Weighted HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology Classical
universe h b r i₀

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 2100000 in
/-- The signed row for a regular dilation, with the mass in each denominator
measured at the original representative in the twisted transfer datum. -/
def SignedFiberWeightsStatement : Prop :=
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
    let G := GeneralLinear n E
    let θ := glTwist σ n hσ
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (V : Set H) (δ : ℝ)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
      (u : SchwartzBruhat G),
      e.target ⊆ V → δ ≠ 0 → TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
      ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∧
        ∀ {I : Type b} (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I)
          (γ : I) (d₀ rank : ℕ) (t : Fˣ) (s : ℂ),
          D.IsNormalized μ → (∀ k, let y := D.rep γ k
            IsSeparable E (y * θ y).val) → Module.finrank F T = d₀ + rank → s ≠ 0 →
          ∃ (R : OrbitRow ν T) (idx : Fin R.count ↪ D.Rep γ) (p : Fin R.count → G)
            (m : Fin R.count → ℝ),
            (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ U,
              IsTwistedConjugate ⊤ θ.toMonoidHom (D.rep γ j) (ι (e v))) ∧
            (∀ k, let y := D.rep γ (idx k)
                  let x := (R.term k).x
                  let K := LinearMap.ker (d x)
                  let db := pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)
                  t ^ 2 • x ∈ U ∧ (p k)⁻¹ * y * θ (p k) = ι (e (t ^ 2 • x)) ∧
                  (R.term k).weight = D.factor γ y / ((δ : ℂ) * s * dilationRadius t ^ d₀) ∧
                  0 < m k ∧ (R.term k).SelfDualMass ψ β e (d x) (m k : ℂ) ∧
                  ∃ W ∈ 𝓝 (0 : K), ∀ S ⊆ W, IsOpen S → IsCompact S →
                    (D.centralizerMeasure y).real {z | (p k)⁻¹ * z.val * p k ∈
                      ι '' ((e ∘ K.subtype) '' S)} = m k * db.real S) ∧
            (∀ φ, Function.support (regularDilation d₀ t φ) ⊆ U →
              s * ((dilationRadius t ^ 2) ^ rank)⁻¹ * R.value φ =
                ∑ j, D.factor γ (D.rep γ j) * twistedOrbitalIntegral θ.toMonoidHom
                  (D.rep γ j) (D.quotientMeasure (D.rep γ j))
                  (tensorLift e P u (regularDilation d₀ t φ))) ∧
            ∀ {J : Type i₀} [Fintype J] (A : J → OrbitRow ν T) (a : J → ℂ),
              (∀ j k, IsSeparable E (i ((A j).term k).x) ∧
                ((A j).term k).SelfDualMass ψ β e (d ((A j).term k).x) 1) →
              (RowChecks (Sum.elim (fun _ : Unit => R) A) (Sum.elim (fun _ => 1) (-a)) ↔
                ∀ z : T, (∑ k with z ∈ orbit H (R.term k).x, (R.term k).weight / (m k : ℂ)) =
                  ∑ j, a j * ∑ k with z ∈ orbit H ((A j).term k).x, ((A j).term k).weight)

end Langlands.Endoscopy.Generic
