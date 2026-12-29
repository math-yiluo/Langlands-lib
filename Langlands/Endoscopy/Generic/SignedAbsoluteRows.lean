import Langlands.Endoscopy.Generic.SignedClassWeights
import Langlands.Endoscopy.Generic.SignedCentralizerMass
import Langlands.Endoscopy.Generic.SignedFactorWeights

/-! # Transfer to regular signed rows with absolute factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace MulAction TraceFormula
  QuotientIntegration QuasiSplitUnitary BaseChange Weighted HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology Classical
open Tempered.DirectProduct
universe h b r v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 3500000 in
/-- Construct weights on a given self-dual regular row. At every matched
lift compare the weight with the leading phase by an equivalence involving
the transfer scalar and the actual local centralizer volume coefficient. -/
def SignedAbsoluteRowsStatement : Prop :=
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
      ∀ W ∈ 𝓝 (0 : T), ∃ (U : Set T) (V₁ : ∀ C : RootChart F, Set C.K)
        (V₂ : ∀ Q : PairingChart.{0,v} F, Set Q.T),
        IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∩ W ∧
        (∀ C, IsOpen (V₁ C) ∧ 0 ∈ V₁ C) ∧ (∀ Q, IsOpen (V₂ Q) ∧ Q.a ∈ V₂ Q) ∧
        ∀ {I : Type b} (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I)
          (N : I → G → Prop) (γ : I) (t : Fˣ) (v : T)
          (ε : DirectProduct.Epsilon F) (ω : DirectProduct.WhittakerData F),
          D.IsNormalized μ → IsClassSystem θ.toMonoidHom N D.rep →
          t ^ 2 • v ∈ e.source → (i v).charpoly.Separable →
          (∀ j, let y := D.rep γ j
            (y * θ y).val.charpoly = (ι (e (t ^ 2 • v)) ^ 2).val.charpoly) →
          let c := (ε.value ω.character : ℂ)
          let s := c * ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ)
          ∀ B : OrbitRow ν T,
            (∀ j l, (B.term j).x ∈ orbit H (B.term l).x → j = l) →
            (∀ y, (∃ q : G, i y = q.val * i v * (q⁻¹).val) ↔
              ∃ j, y ∈ orbit H (B.term j).x) →
            (∀ j, (B.term j).SelfDualMass ψ β e (d (B.term j).x) 1) →
            ∃ w : Fin B.count → ℂ,
              let B' := B.withWeights (fun j => w j * Δ₁ (B.term j).x)
              (∀ φ, Function.support (regularDilation d₀ t φ) ⊆ U →
                s * ((dilationRadius t ^ 2) ^ rank)⁻¹ * B'.value φ =
                  ∑ k, D.factor γ (D.rep γ k) * twistedOrbitalIntegral θ.toMonoidHom
                    (D.rep γ k) (D.quotientMeasure (D.rep γ k))
                    (tensorLift e P u (regularDilation d₀ t φ))) ∧
              ∀ j x, x ∈ orbit H (B.term j).x → t ^ 2 • x ∈ U →
                let g := ι (e (t ^ 2 • x))
                (¬ N γ g → w j = 0) ∧
                ∀ k (p : G), let y := D.rep γ k
                  p⁻¹ * y * θ p = g →
                  ∃ m : ℝ, 0 < m ∧
                    (∀ b, SignedCentralizerMass (D.centralizerMeasure y) ι e ψ β p (d x) b ↔ b = m) ∧
                    ∀ (R : Pieces F) (M : RootCoordinates R.roots) (J K : PairingChart.{0,v} F),
                      FullTorusMatrix (A y) R.sourceLie → M.Displays V₁ t →
                      J.Displays V₂ R.splitting → K.Displays V₂ R.inv →
                      ∃ h : M.Regular, let L := M.product h * J.value * K.value
                        let C := (τ : ℂ) * (m : ℂ) * (R.absolute ε ω * R.targetLie.root)
                        (D.factor γ y = C ↔ w j = (L : ℂ)) ∧
                        (D.factor γ y = C → (∀ l, ProperSpace (M.chart l).K) →
                          J.Liftable → K.Liftable → ‖w j‖ = 1)

end Langlands.Endoscopy.Generic
