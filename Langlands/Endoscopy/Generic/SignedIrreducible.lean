import Langlands.Endoscopy.Generic.SignedTests
import Langlands.Endoscopy.Generic.SignedShell

/-! # Twisted expansions for irreducible representations with signed involution -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open GeneralLinear HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter
open Tempered NormedSpace Whittaker MulAction ECR
open scoped _root_.Topology NNReal
universe h w

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- A common twisted character expansion on every normalized lift, assuming
existence of quotient orbital distributions for the nilpotent skew matrices. -/
def SignedIrreducibleStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {E : Type} [NontriviallyNormedField E] [CharZero E] [CompleteSpace E] [IsUltrametricDist E]
    [NonarchimedeanAddGroup E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [ProperSpace T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T] [ContinuousSMul H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    let G := GeneralLinear (n+1) E
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    let θ := glTwist σ (n+1) hσ
    let U := upperUnipotent (n+1) E
    let χ := standardCharacter (ψ.tracePullback (E := E)) n
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := m ^ Module.finrank F (X × Y)
    let τ := m ^ (Module.finrank F Y - Module.finrank F X)
    let r := Real.sqrt τ / Real.sqrt δ
    let N := {v : T | IsNilpotent (i v)}
    ∀ (ι : H →* G), Topology.IsEmbedding ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
      Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
      (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
      ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
        (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (dT : AdditiveHaarMeasure T),
      (∀ v ∈ N, ∃ D, QuotientOrbital ν v D) →
      Continuous θ ∧ SMulCommClass H F T ∧ 0 < δ ∧ 0 < τ ∧
      ∃ (V : Set H) (f : OpenPartialHomeomorph T H) (β : LinearMap.BilinForm F T)
        (hs : β.IsSymm) (hn : β.Nondegenerate) (t : ℕ → Fˣ) (c : ℝ≥0)
        (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G) (u : SchwartzBruhat G),
        let R := pairingFourierSB ψ hs hn dT
        let S := tensorLift f P u
        IsClopen V ∧ 1 ∈ V ∧ (∀ j h : H, j * h * j⁻¹ ∈ V ↔ h ∈ V) ∧
        0 ∈ f.source ∧ f 0 = 1 ∧ f.target ⊆ V ∧
        (∀ v ∈ f.source, (ι (f v)).val = exp (i v)) ∧
        (∀ v w, β v w = signedTraceForm F E (n+1) (i v) (i w)) ∧
        Tendsto (fun n => (t n : F)) atTop (𝓝 0) ∧
        0 < c ∧ (c • ν).IsHaarMeasure ∧ (c • ν).IsMulRightInvariant ∧
        IsTwistedPush μ (c • ν) θ ι V P ∧ TwistedFibers (c • ν) θ ι V δ P ∧
        Distribution.ofMeasure μ u = 1 ∧
        ∀ {W : Type w} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W)
          (ha : IsAdmissible ρ) (A : TwistedExtension θ ρ),
          let D := BaseChange.twistedDistribution μ ρ ha A.op.toLinearMap
          ρ.IsIrreducible →
          ∃ (O : Type) (_ : Fintype O) (Γ : CharacterGerm.{0,0,0,0} Unit T O) (r₀ : O),
            SignedGermData (c • ν) i z Γ r₀ ∧
            (∀ a, SquareHomogeneous F (Γ.regular a) Γ.dim) ∧
            (∀ j, SquareHomogeneous F (Γ.lower j) (Γ.lowerDim j)) ∧
            LinearIndependent ℂ (fun a => (Γ.regular a).comp R) ∧
            (∀ v, Distribution.ofMeasure μ v = 1 → TwistedGerm Γ R (tensorLift f P v) D) ∧
            ∃ B : ℕ → CompactType μ, CompactType.Approximates B U χ ∧ CompactType.Stable B ∧
              (∀ᶠ n in atTop, (B n).Invariant θ) ∧ 0 < r ∧ IsolatesCompact Γ R S θ B r₀ r

end Langlands.Endoscopy.Generic
