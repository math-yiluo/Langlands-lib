import Langlands.Endoscopy.Generic.SignedTests
import Langlands.Endoscopy.Generic.TwistedLocalHowe

/-! # Shell criterion for signed inverse transpose -/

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

/-- In the full fixed group of the signed twist, it suffices to contract
nilpotents on a single shell and lift the inverse lattice shifts by brackets. -/
def SignedShellStatement : Prop :=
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
    (i : T →ₗ[F] Matrix (Fin n) (Fin n) E) (p : Fˣ) (L : AddSubgroup T),
    let G := GeneralLinear n E
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    let θ := glTwist σ n hσ
    let N := {v : T | IsNilpotent (i v)}
    ∀ (ι : H →* G), Topology.IsEmbedding ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
      Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ n v = -v) →
      (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
      Tendsto (fun a : ℕ => (p : F) ^ a) atTop (𝓝 0) → IsOpen (L : Set T) → IsCompact (L : Set T) →
      (∀ x ∈ (L : Set T) \ (Homeomorph.smul p '' (L : Set T)), x ∈ N →
        ∃ g : H, p⁻¹ • g • x ∈ L ∧ ∀ s ∈ L, ∃ u y : T,
          u - g⁻¹ • s ∈ L ∧ i u = i y * i x - i x * i y) →
      ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
        (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (dT : AdditiveHaarMeasure T)
        (V : Set H) (δ : ℝ) (f : OpenPartialHomeomorph T H)
        (β : LinearMap.BilinForm F T) (hs : β.IsSymm) (hn : β.Nondegenerate)
        (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G) (u : SchwartzBruhat G),
        IsOpen V → 1 ∈ V → (∀ j h : H, j * h * j⁻¹ ∈ V ↔ h ∈ V) →
        0 ∈ f.source → f 0 = 1 → (∀ v ∈ f.source, (ι (f v)).val = exp (i v)) →
        (∀ v w, β v w = signedTraceForm F E n (i v) (i w)) →
        IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P → δ ≠ 0 →
        Distribution.ofMeasure μ u = 1 →
        ∀ {O : Type} [Fintype O] (Γ : CharacterGerm.{0,0,0,0} Unit T O),
          Γ.FiniteCone H N → (∀ b, SquareHomogeneous F (Γ.regular b) Γ.dim) →
          (∀ j, SquareHomogeneous F (Γ.lower j) (Γ.lowerDim j)) →
          ∀ {W : Type w} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
            (hπ : IsAdmissible π) (A : TwistedExtension θ π), π.IsIrreducible →
            ∃ b c, ∀ v, Distribution.ofMeasure μ v = 1 →
              TwistedGerm (Γ.withCoefficients b c) (pairingFourierSB ψ hs hn dT) (tensorLift f P v)
                (BaseChange.twistedDistribution μ π hπ A.op.toLinearMap)

end Langlands.Endoscopy.Generic
