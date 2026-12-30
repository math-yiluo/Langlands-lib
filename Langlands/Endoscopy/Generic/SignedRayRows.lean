import Langlands.Endoscopy.Generic.SignedAbsoluteRows
import Langlands.Endoscopy.Generic.SignedTorusCoordinates
import Langlands.Endoscopy.Generic.FactorRay

/-! # A fixed signed transfer row along contracting square rays -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace MulAction TraceFormula Filter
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

set_option maxHeartbeats 4000000 in
/-- The leading factors at one lift per matching orbit give one fixed Lie
row computing the transfer sum eventually along a square contraction. -/
def SignedRayRowsStatement : Prop :=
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
      ∃ source : G → LieQuotient F,
        (∀ y, (y * θ y).val.charpoly.Separable → ∀ p : G,
          FullTorusMatrix (signedTangentAction σ hσ (p⁻¹ * y * θ p)) (source y)) ∧
        ∀ {I : Type b} (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I)
          (N : I → G → Prop) (γ : ℕ → I) (t : ℕ → Fˣ) (v : T)
          (ε : DirectProduct.Epsilon F) (ω : WhittakerData F),
          D.IsNormalized μ → IsClassSystem θ.toMonoidHom N D.rep →
          Tendsto (fun l => (t l : F)) atTop (𝓝 0) → (i v).charpoly.Separable →
          let g := fun l x => ι (e (t l ^ 2 • x))
          (∀ᶠ l in atTop, ∀ k, let y := D.rep (γ l) k
            (y * θ y).val.charpoly = (g l v ^ 2).val.charpoly) →
          let c := (ε.value ω.character : ℂ)
          let s := c * ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ)
          ∀ B : OrbitRow ν T,
            (∀ j l, (B.term j).x ∈ orbit H (B.term l).x → j = l) →
            (∀ y, (∃ q : G, i y = q.val * i v * (q⁻¹).val) ↔
              ∃ j, y ∈ orbit H (B.term j).x) →
            (∀ j, (B.term j).SelfDualMass ψ β e (d (B.term j).x) 1) →
            ∀ (S : Set (Fin B.count)) (Q : S → FactorRay.{0,v} F),
              (∀ᶠ l in atTop, ∀ j, j ∉ S → ¬ N (γ l) (g l (B.term j).x)) →
              (∀ᶠ l in atTop, ∀ j : S,
                let x := (B.term j.val).x
                ∃ (k : D.Rep (γ l)) (p : G) (m : ℝ) (R : Pieces F),
                  let y := D.rep (γ l) k
                  p⁻¹ * y * θ p = g l x ∧
                  SignedCentralizerMass (D.centralizerMeasure y) ι e ψ β p (d x) m ∧
                  (Q j).Presents R (t l) ∧ R.sourceLie = source y ∧
                  D.factor (γ l) y = (τ : ℂ) * (m : ℂ) * (R.absolute ε ω * R.targetLie.root)) →
              ∃ w : Fin B.count → ℂ,
                (∀ j, j ∉ S → w j = 0) ∧
                (∀ j : S, ∃ h : (Q j).Regular, w j.val = ((Q j).leading h : ℂ) ∧
                  ((Q j).Unitary → ‖w j.val‖ = 1)) ∧
                let B' := B.withWeights (fun j => w j * Δ₁ (B.term j).x)
                ∀ φ, ∀ᶠ l in atTop,
                  s * ((dilationRadius (t l) ^ 2) ^ rank)⁻¹ * B'.value φ =
                    ∑ k, D.factor (γ l) (D.rep (γ l) k) * twistedOrbitalIntegral θ.toMonoidHom
                      (D.rep (γ l) k) (D.quotientMeasure (D.rep (γ l) k))
                      (tensorLift e P u (regularDilation d₀ (t l) φ))

end Langlands.Endoscopy.Generic
