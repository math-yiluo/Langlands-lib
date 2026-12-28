import Langlands.Endoscopy.Generic.SignedAdjointDiscriminant
import Mathlib.FieldTheory.Separable
import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.DiscriminantMassStatement
import Langlands.Endoscopy.Generic.RowChecks
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Endoscopy.Generic.TwistedChartTransfer
import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # Normalizing a signed transfer row by discriminants -/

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

set_option maxHeartbeats 2600000 in
/-- The twisted and Lie discriminants cancel in the comparison of signed
rows, leaving the lower versus upper moving factor and the mass measured
on the original twisted centralizer. -/
def SignedFiberComparisonStatement : Prop :=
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
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (e : OpenPartialHomeomorph T H)
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T) (d : T → T →ₗ[F] T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (ι (e y)).val = exp (i y)) →
    β.Nondegenerate → (∀ y z, β y z = signedTraceForm F E (n+1) (i y) (i z)) →
    (∀ y z, i (d y z) = i y * i z - i z * i y) →
    let G := GeneralLinear (n+1) E
    let θ := glTwist σ (n+1) hσ
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    let a := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := a ^ Module.finrank F (X × Y)
    let τ := a ^ (Module.finrank F Y - Module.finrank F X)
    let A := fun y : G => signedTangentAction σ hσ y
    let Δ := fun y => (twistedDiscriminantFactor F (A y) : ℂ)
    let Δ₁ := fun x => (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (detModuloKernel (d x))) : ℂ)
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (V : Set H)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
      (u : SchwartzBruhat G),
      e.target ⊆ V → TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
      ∀ W ∈ 𝓝 (0 : T), ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∩ W ∧
        ∀ {I : Type b} (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I)
          (γ : I) (d₀ rank : ℕ) (t : Fˣ) (c : ℂ),
          D.IsNormalized μ → (∀ k, let y := D.rep γ k
            IsSeparable E (y * θ y).val ∧
            ∀ v ∈ U, ∀ p : G, p⁻¹ * y * θ p = ι (e v) →
            Module.finrank F (LinearMap.ker (1 - (A y).toLinearMap)) = rank) →
          Module.finrank F T = d₀ + rank → c ≠ 0 →
          let s := c * ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ)
          ∃ (R : OrbitRow ν T) (idx : Fin R.count ↪ D.Rep γ) (p : Fin R.count → G)
            (m : Fin R.count → ℝ),
            (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ U,
              IsTwistedConjugate ⊤ θ.toMonoidHom (D.rep γ j) (ι (e v))) ∧
            (∀ k, let y := D.rep γ (idx k)
                  let x := (R.term k).x
                  let K := LinearMap.ker (d x)
                  let db := pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)
                  t ^ 2 • x ∈ U ∧ (p k)⁻¹ * y * θ (p k) = ι (e (t ^ 2 • x)) ∧
                  Δ y ≠ 0 ∧ Δ y = (Real.sqrt δ : ℂ) * dilationRadius t ^ d₀ * Δ₁ x ∧
                  (R.term k).weight = D.factor γ y / (Δ y * c * (Real.sqrt τ : ℂ)) * Δ₁ x ∧
                  0 < m k ∧ (R.term k).SelfDualMass ψ β e (d x) (m k : ℂ) ∧
                  ∃ Ω ∈ 𝓝 (0 : K), ∀ S ⊆ Ω, IsOpen S → IsCompact S →
                    (D.centralizerMeasure y).real {z | (p k)⁻¹ * z.val * p k ∈
                      ι '' ((e ∘ K.subtype) '' S)} = m k * db.real S) ∧
            (∀ φ, Function.support (regularDilation d₀ t φ) ⊆ U →
              s * ((dilationRadius t ^ 2) ^ rank)⁻¹ * R.value φ =
                ∑ j, D.factor γ (D.rep γ j) * twistedOrbitalIntegral θ.toMonoidHom
                  (D.rep γ j) (D.quotientMeasure (D.rep γ j))
                  (tensorLift e P u (regularDilation d₀ t φ))) ∧
            ∀ {J : Type i₀} [Fintype J] (B : J → OrbitRow ν T) (b : J → ℂ),
              (∀ j k, IsSeparable E (i ((B j).term k).x) ∧
                ((B j).term k).SelfDualMass ψ β e (d ((B j).term k).x) 1) →
              (RowChecks (Sum.elim (fun _ : Unit => R) B) (Sum.elim (fun _ => 1) (-b)) ↔
                ∀ z : T, (∑ k with z ∈ orbit H (R.term k).x,
                  let y := D.rep γ (idx k)
                  D.factor γ y / (Δ y * c * (Real.sqrt τ : ℂ) * (m k : ℂ))) =
                  ∑ j, b j * ∑ k with z ∈ orbit H ((B j).term k).x,
                    ((B j).term k).weight / Δ₁ ((B j).term k).x)

end Langlands.Endoscopy.Generic
