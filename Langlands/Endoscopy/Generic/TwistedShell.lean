import Langlands.Endoscopy.Generic.TwistedLocalHowe
import Langlands.Endoscopy.Generic.TwistedCoordinates
import Langlands.Endoscopy.Generic.TwistedBox
import Langlands.Endoscopy.Generic.TwistedNorm

/-! # Twisted character expansion from contraction and commutators -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered ECR
open scoped _root_.Topology
universe g h u v o k a

/-- One lattice with contraction and commutator lifts suffices for the
shell argument on the fixed Lie space. The same expansion works for all
normalized first factors of the twisted push. -/
def TwistedShellStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {M Y : Type} [NormedAddCommGroup M] [NormedSpace F M] [CompleteSpace M]
    [FiniteDimensional F M] [IsModuleTopology F M]
    [NormedAddCommGroup Y] [NormedSpace F Y] [CompleteSpace Y]
    [FiniteDimensional F Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace (M × Y)] [BorelSpace (M × Y)]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    {B : LinearMap.BilinForm F (M × Y)} (_hS : B.IsSymm) (_hN : B.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (_d : AdditiveHaarMeasure (M × Y))
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SigmaCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [DistribMulAction H Y] [SMulCommClass H F Y] [ContinuousSMul H Y]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (v : SchwartzBruhat G) {E : Type v} [AddCommGroup E] [Module ℂ E]
    (π : Representation ℂ G E) (hπ : IsAdmissible π) (W : TwistedExtension θ π)
    [DistribMulAction G (M × Y)] [SMulCommClass G F (M × Y)] [ContinuousConstSMul G (M × Y)]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] (χ : M × Y → Z)
    (e : OpenPartialHomeomorph (M × Y) G) (f : OpenPartialHomeomorph Y H)
    {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    (i : Y →ₗ[F] A) (ρ : H →* A) (p : Fˣ) (L : AddSubgroup Y)
    {O : Type o} [Fintype O] (D : CharacterGerm.{0,0,o,k} Unit Y O),
    let N := {y : Y | χ (0,y) = χ 0}
    let Θ := BaseChange.twistedDistribution μ π hπ W.op.toLinearMap
    (∀ z y, B z (0,y) = β z.2 y) → Continuous χ → (∀ (j : G) z, χ (j • z) = χ z) →
    (∀ (j : G) z w, B (j • z) (j • w) = B z w) →
    ChartAddition F e → 0 ∈ f.source → f 0 = 1 →
    (∀ᶠ y in 𝓝 (0 : Y), ι (f y) = e (0,y)) →
    (∀ᶠ x in 𝓝 (0 : M), (θ (e (x,0)))⁻¹ = e (x,0)) →
    (∀ (j : G) z, z ∈ e.source → j • z ∈ e.source → e (j • z) = j * e z * j⁻¹) →
    (∀ (g : H) y, y ∈ f.source → g • y ∈ f.source → f (g • y) = g * f y * g⁻¹) →
    (∀ (g : H) x y, β (g • x) (g • y) = β x y) →
    (∀ g : H, MeasurePreserving (Homeomorph.smul g) dY.measure dY.measure) →
    Continuous θ → Continuous ι → Function.Injective ι → (∀ m, θ (ι m) = ι m) →
    IsOpen V → 1 ∈ V → (∀ h m : H, h * m * h⁻¹ ∈ V ↔ m ∈ V) →
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P → δ ≠ 0 →
    Distribution.ofMeasure μ v = 1 → π.IsIrreducible →
    Topology.IsEmbedding i → Continuous ρ → (∀ y ∈ f.source, ρ (f y) = NormedSpace.exp (i y)) →
    (∀ (g : H) y, i (g • y) = ρ g * i y * ρ g⁻¹) →
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    (∀ x ∈ (L : Set Y) \ (Homeomorph.smul p '' (L : Set Y)), x ∈ N →
      ∃ g : H, p⁻¹ • g • x ∈ L ∧ ∀ s ∈ L, ∃ u y : Y,
        u - g⁻¹ • s ∈ L ∧ i u = i y * i x - i x * i y) →
    D.FiniteCone H N → (∀ b, SquareHomogeneous F (D.regular b) D.dim) →
    (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) →
    ∃ b c, ∀ w, Distribution.ofMeasure μ w = 1 →
      TwistedGerm (D.withCoefficients b c) (pairingFourierSB ψ hs hn dY) (tensorLift f P w) Θ

end Langlands.Endoscopy.Generic
