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

/-! # Local transfer factors for a regular signed class system -/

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
/-- The signed comparison on every supported test is equivalent to one
factor equation at each lift and zero weights at unmatched chart points. -/
def SignedClassWeightsStatement : Prop :=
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
          (N : I → G → Prop) (γ : I) (t : Fˣ) (c : ℂ) (v : T),
          D.IsNormalized μ → IsClassSystem θ.toMonoidHom N D.rep →
          c ≠ 0 → t ^ 2 • v ∈ e.source → (i v).charpoly.Separable →
          (∀ j, let y := D.rep γ j
            (y * θ y).val.charpoly = (ι (e (t ^ 2 • v)) ^ 2).val.charpoly) →
          let s := c * ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ)
          ∀ B : OrbitRow ν T,
            (∀ j l, (B.term j).x ∈ orbit H (B.term l).x → j = l) →
            (∀ y, (∃ q : G, i y = q.val * i v * (q⁻¹).val) ↔
              ∃ j, y ∈ orbit H (B.term j).x) →
            (∀ j, (B.term j).SelfDualMass ψ β e (d (B.term j).x) 1) →
            ∀ w : Fin B.count → ℂ,
              let B' := B.withWeights (fun j => w j * Δ₁ (B.term j).x)
              (∀ φ, Function.support (regularDilation d₀ t φ) ⊆ U →
                s * ((dilationRadius t ^ 2) ^ rank)⁻¹ * B'.value φ =
                  ∑ k, D.factor γ (D.rep γ k) * twistedOrbitalIntegral θ.toMonoidHom
                    (D.rep γ k) (D.quotientMeasure (D.rep γ k))
                    (tensorLift e P u (regularDilation d₀ t φ))) ↔
              ∀ j x, x ∈ orbit H (B.term j).x → t ^ 2 • x ∈ U →
                let g := ι (e (t ^ 2 • x))
                (¬ N γ g → w j = 0) ∧
                ∀ k (p : G), let y := D.rep γ k
                  p⁻¹ * y * θ p = g →
                  let K := LinearMap.ker (d x)
                  let db := pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)
                  ∃ m : ℝ, 0 < m ∧ Δ y ≠ 0 ∧
                    (∀ b : ℝ, (∃ Ω ∈ 𝓝 (0 : K), ∀ S ⊆ Ω, IsOpen S → IsCompact S →
                      (D.centralizerMeasure y).real {z | p⁻¹ * z.val * p ∈
                        ι '' ((e ∘ K.subtype) '' S)} = b * db.real S) ↔ b = m) ∧
                    D.factor γ y = w j * (Δ y * c * (Real.sqrt τ : ℂ) * (m : ℂ))

end Langlands.Endoscopy.Generic
