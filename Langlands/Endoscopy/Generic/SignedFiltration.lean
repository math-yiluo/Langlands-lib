import Langlands.Endoscopy.Generic.ExponentialFiltration
import Langlands.Endoscopy.Generic.InvolutionPush
import Langlands.Endoscopy.Generic.SignedBrackets
import Langlands.Endoscopy.Generic.SignedDirections

/-! # Twisted compact tests in simultaneous signed coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open GeneralLinear HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter
open Tempered NormedSpace Whittaker
open scoped Pointwise _root_.Topology NNReal
universe h o k

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- The signed twist in simultaneous triangular coordinates supplies a
normalized push and fixed exponential chart. Compact tests isolating the
specified germ follow under homogeneity, support and orbit patch hypotheses. -/
def SignedFiltrationStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {E : Type} [NontriviallyNormedField E] [CharZero E] [CompleteSpace E] [IsUltrametricDist E]
    [NonarchimedeanAddGroup E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {X Y T : Type} [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
    [IsUltrametricDist X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [ProperSpace Y] [IsModuleTopology F (X × Y)]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [ProperSpace T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (i : ((X × Y) × T) ≃L[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (q : T →L[F] T) (z : T),
    let G := GeneralLinear (n+1) E
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    let θ := glTwist σ (n+1) hσ
    let U := upperUnipotent (n+1) E
    let χ := standardCharacter (ψ.tracePullback (E := E)) n
    let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := m ^ Module.finrank F (X × Y)
    let l := Module.finrank F Y - Module.finrank F X
    let r := Real.sqrt (m ^ l) / Real.sqrt δ
    let A := oppositeUnitShift (n+1) E
    ∀ (ι : H →* G), Topology.IsEmbedding ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
      (∀ y, signedAdjoint σ (n+1) (i y) = -i (-y.1,y.2)) →
      (∀ y, i ((y.1.1,0),q y.2) = strictUpperProjection F E (n+1) (i y)) →
      i (0,z) = A → Module.finrank F X ≤ Module.finrank F Y →
      ∃ (V : Set H) (f : OpenPartialHomeomorph T H) (β : LinearMap.BilinForm F T)
        (hs : β.IsSymm) (hn : β.Nondegenerate) (d : Module.End F T)
        (Z : AddSubgroup T) (s : Fˣ),
        let t := fun n : ℕ => s ^ n
        let hβ := isSelfDualBicharacter_pairingCharacter ψ hs hn
        IsClopen V ∧ 1 ∈ V ∧ (∀ j h : H, j * h * j⁻¹ ∈ V ↔ h ∈ V) ∧
        0 ∈ f.source ∧ f 0 = 1 ∧ f.target ⊆ V ∧
        (∀ v ∈ f.source, (ι (f v)).val = exp (i (0,v))) ∧
        (∀ v w, β v w = signedTraceForm F E (n+1) (i (0,v)) (i (0,w))) ∧
        (∀ v, i (0,d v) = A * i (0,v) - i (0,v) * A) ∧
        IsOpen (Z : Set T) ∧ IsCompact (Z : Set T) ∧ ‖(s : F)‖ < 1 ∧
        Tendsto (fun n => (t n : F)) atTop (𝓝 0) ∧
        (∀ c : Fˣ, ∀ v, d v ∈ scaledSubgroup (hβ.annihilator (Z : Set T)) c ↔
          v ∈ scaledSubgroup Z c ⊔ (LinearMap.ker d).toAddSubgroup) ∧
        ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
          (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (dT : AdditiveHaarMeasure T),
          ∃ (c : ℝ≥0) (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
            (u : SchwartzBruhat G), 0 < c ∧ (c • ν).IsHaarMeasure ∧ (c • ν).IsMulRightInvariant ∧
            IsTwistedPush μ (c • ν) θ ι V P ∧ TwistedFibers (c • ν) θ ι V δ P ∧
            Distribution.ofMeasure μ u = 1 ∧
            (∀ᶠ n in atTop, (c • ν).real (f '' (scaledSubgroup Z (t n) : Set T)) =
              dT.measure.real (scaledSubgroup Z (t n) : Set T)) ∧
            ∀ [MulAction H T] {O : Type o} [Fintype O] (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
              (∀ j, SquareHomogeneous F (Γ.regular j) Γ.dim) →
              (∀ j, SquareHomogeneous F (Γ.lower j) (Γ.lowerDim j)) →
              (∀ j, j ≠ r₀ → z ∉ (Γ.regular j).support) → (∀ j, z ∉ (Γ.lower j).support) →
              OrbitPatch H z (Γ.regular r₀) Γ.dim (fun n => dilationRadius (t n))
                (fun n => {y : T | y - z ∈ scaledSubgroup (hβ.annihilator (Z : Set T)) (t n)}) →
              ∃ B : ℕ → CompactType μ, CompactType.Approximates B U χ ∧ CompactType.Stable B ∧
                (∀ᶠ n in atTop, (B n).Invariant θ) ∧ 0 < r ∧
                IsolatesCompact Γ (pairingFourierSB ψ hs hn dT) (tensorLift f P u) θ B r₀ r

end Langlands.Endoscopy.Generic
