import Langlands.Endoscopy.Generic.TwistedNorm

/-! # Exact trace on a family of contracted tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory ECR Filter Whittaker Tempered
open HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

universe g v f x o k

/-- Compact isolation supplies arbitrarily small Lie tests whose twisted trace
is constant through every normalized dilation in the expansion neighborhood. -/
def TwistedConstantStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ha : IsAdmissible ρ) {θ : MulAut G} (A : TwistedExtension θ ρ)
    (N : Subgroup G) (χ : N →* ℂˣ) (ℓ : functionals N χ ρ) (C : ℕ → CompactType μ)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
    {β : LinearMap.BilinForm F X} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dX : AdditiveHaarMeasure X) {O : Type o} [Fintype O]
    (B : CharacterGerm.{0,x,o,k} Unit X O) (S : SchwartzBruhat X → SchwartzBruhat G)
    (r₀ : O) (d : ℝ),
    let T := pairingFourierSB ψ hs hn dX
    let D := BaseChange.twistedDistribution μ ρ ha A.op.toLinearMap
    ℓ.val ≠ 0 → (∀ v, ℓ.val (A.op v) = ℓ.val v) →
    (∀ ω : functionals N χ ρ, ∃ b : ℂ, ω = b • ℓ) →
    CompactType.Approximates C N χ → CompactType.Stable C → (∀ᶠ m in atTop, (C m).Invariant θ) →
    (∀ r, SquareHomogeneous F (B.regular r) B.dim) →
    (∀ j, SquareHomogeneous F (B.lower j) (B.lowerDim j)) →
    TwistedGerm B T S D → 0 < d → IsolatesCompact B T S θ C r₀ d →
    B.coeff () r₀ = (d : ℂ) ∧ (d : ℂ) ≠ 0 ∧ ∃ W ∈ 𝓝 (0 : X), ∀ U ∈ 𝓝 (0 : X),
      ∃ φ : SchwartzBruhat X, Function.support φ ⊆ U ∧ D (S φ) = (d : ℂ) ∧
        (∀ c : Fˣ, Function.support (regularDilation B.dim c φ) ⊆ W →
          D (S (regularDilation B.dim c φ)) = (d : ℂ)) ∧
        ∀ t : ℕ → Fˣ, Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
          ∀ᶠ n in atTop, D (S (regularDilation B.dim (t n) φ)) = (d : ℂ)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TwistedConstantStatement
