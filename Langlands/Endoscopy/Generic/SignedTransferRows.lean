import Langlands.Endoscopy.Generic.SignedTests
import Langlands.Endoscopy.Classical.UnitaryParabolic
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Twisted transfer rows for the signed matrix chart at every scale -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered QuasiSplitUnitary MulAction Filter NormedSpace
  TraceFormula _root_.Polynomial
open scoped _root_.Topology _root_.Matrix.Norms.Elementwise

universe b r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 1100000 in
/-- The exact weighted Lie rows whose values give the twisted matching sum for
the signed tensor chart after the common codimension correction. -/
def SignedTransferRowsStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
    [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ),
    let G := GeneralLinear (n+1) E
    let H := groupOf σ (n+1)
    let ι := H.subtype
    let X := signedFixed σ (n+1)
    let i := X.subtype
    let θ := glTwist σ (n+1) hσ
    letI : IsModuleTopology F X := isModuleTopologyOfFiniteDimensional
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace H := _root_.borel H
    letI : BorelSpace H := ⟨rfl⟩
    let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := m ^ Module.finrank F (signedMovingUpper σ (n+1) × signedMovingLower σ (n+1))
    ∀ [MulAction H X] [ContinuousSMul H X]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
      (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
      (V : Set H) (e : OpenPartialHomeomorph X H)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
      (u : SchwartzBruhat G),
      (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
      0 ∈ e.source → e.target ⊆ V → (∀ v ∈ e.source, (ι (e v)).val = exp (i v)) →
      TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u = 1 →
      ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧ U ⊆ e.source ∧
        ∀ {I : Type b} (T : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I)
          (N : I → G → Prop) (d rank : ℕ) (s : ℂ) (t : ℕ → Fˣ),
          T.IsNormalized μ → IsClassSystem θ.toMonoidHom N T.rep →
          (∀ γ v, v ∈ U → N γ (ι (e v)) → ∃ p : _root_.Polynomial F,
            p.Separable ∧ aeval (i v) p = 0) →
          Module.finrank F X = d + rank → s ≠ 0 → Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
          ∃ R : ℕ → I → OrbitRow ν X,
            (∀ l γ, let A := R l γ
              ∃ idx : Fin A.count ↪ T.Rep γ,
                (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ U,
                  IsTwistedConjugate ⊤ θ.toMonoidHom (T.rep γ j) (ι (e v))) ∧
                (∀ v, t l ^ 2 • v ∈ U → (N γ (ι (e (t l ^ 2 • v))) ↔
                  ∃! k, v ∈ orbit H (A.term k).x)) ∧
                ∀ k, let y := T.rep γ (idx k)
                     let v := t l ^ 2 • (A.term k).x
                     v ∈ U ∧ IsTwistedConjugate ⊤ θ.toMonoidHom y (ι (e v)) ∧
                     (A.term k).weight = T.factor γ y / ((δ : ℂ) * s * dilationRadius (t l) ^ d)) ∧
            ∀ φ : SchwartzBruhat X, ∀ᶠ l in atTop,
              T.Matches (fun γ => (s * ((dilationRadius (t l) ^ 2) ^ rank)⁻¹) • (R l γ).value)
                (tensorLift e P u (regularDilation d (t l) φ)) φ

end Langlands.Endoscopy.Generic
