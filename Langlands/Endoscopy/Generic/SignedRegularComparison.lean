import Langlands.Endoscopy.Generic.SignedAdjointDiscriminant
import Mathlib.FieldTheory.Separable
import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.DiscriminantMassStatement
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Endoscopy.Generic.TwistedChartTransfer
import Langlands.Endoscopy.Classical.UnitaryParabolic
import Langlands.Endoscopy.Generic.SignedShift
import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Transfer to any self-dual row on a regular signed fiber -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace MulAction TraceFormula
  QuotientIntegration QuasiSplitUnitary BaseChange Weighted HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology Classical
universe h b r

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 3200000 in
/-- Evaluate a twisted transfer sum on a regular norm fiber by the
self-dual row with discriminant weights and explicit residual factors. -/
def SignedRegularComparisonStatement : Prop :=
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
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T) (d : T → T →ₗ[F] T) (z : T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (ι (e y)).val = exp (i y)) →
    β.Nondegenerate → (∀ y z, β y z = signedTraceForm F E (n+1) (i y) (i z)) →
    (∀ y w, i (d y w) = i y * i w - i w * i y) → i z = oppositeUnitShift (n+1) E →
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
    let rank := Module.finrank F (d z).ker
    let d₀ := Module.finrank F (T ⧸ (d z).ker)
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (V : Set H)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
      (u : SchwartzBruhat G),
      e.target ⊆ V → TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
      ∀ W ∈ 𝓝 (0 : T), ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∩ W ∧
        ∀ {I : Type b} (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I)
          (γ : I) (t : Fˣ) (c : ℂ) (v : T),
          D.IsNormalized μ → c ≠ 0 → t ^ 2 • v ∈ e.source → (i v).charpoly.Separable →
          (∀ j, let y := D.rep γ j
            (y * θ y).val.charpoly = (ι (e (t ^ 2 • v)) ^ 2).val.charpoly) →
          let s := c * ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ)
          ∃ (N : ℕ) (idx : Fin N ↪ D.Rep γ) (p : Fin N → G) (x : Fin N → T) (m : Fin N → ℝ),
            (∀ j, j ∈ Set.range idx ↔ ∃ w ∈ U,
              IsTwistedConjugate ⊤ θ.toMonoidHom (D.rep γ j) (ι (e w))) ∧
            (∀ k, let y := D.rep γ (idx k)
                  let K := LinearMap.ker (d (x k))
                  let db := pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)
                  t ^ 2 • x k ∈ U ∧ (p k)⁻¹ * y * θ (p k) = ι (e (t ^ 2 • x k)) ∧
                  (i (x k)).charpoly = (i v).charpoly ∧ Δ y ≠ 0 ∧ 0 < m k ∧
                  (∀ w, t ^ 2 • w ∈ e.source → (w ∈ orbit H (x k) ↔
                    IsTwistedConjugate ⊤ θ.toMonoidHom y (ι (e (t ^ 2 • w))))) ∧
                  ∃ Ω ∈ 𝓝 (0 : K), ∀ S ⊆ Ω, IsOpen S → IsCompact S →
                    (D.centralizerMeasure y).real {u | (p k)⁻¹ * u.val * p k ∈
                      ι '' ((e ∘ K.subtype) '' S)} = m k * db.real S) ∧
            ∀ B : OrbitRow ν T,
              (∀ j l, (B.term j).x ∈ orbit H (B.term l).x → j = l) →
              (∀ y, (∃ q : G, i y = q.val * i v * (q⁻¹).val) ↔
                ∃ j, y ∈ orbit H (B.term j).x) →
              (∀ j, (B.term j).SelfDualMass ψ β e (d (B.term j).x) 1) →
              let w := fun j => ∑ k with (B.term j).x ∈ orbit H (x k),
                let y := D.rep γ (idx k)
                D.factor γ y / (Δ y * c * (Real.sqrt τ : ℂ) * (m k : ℂ))
              let B' := B.withWeights (fun j => w j * Δ₁ (B.term j).x)
              ∀ φ, Function.support (regularDilation d₀ t φ) ⊆ U →
                s * ((dilationRadius t ^ 2) ^ rank)⁻¹ * B'.value φ =
                  ∑ j, D.factor γ (D.rep γ j) * twistedOrbitalIntegral θ.toMonoidHom
                    (D.rep γ j) (D.quotientMeasure (D.rep γ j))
                    (tensorLift e P u (regularDilation d₀ t φ))

end Langlands.Endoscopy.Generic
