import Langlands.Endoscopy.Generic.TwistedTranslation
import Langlands.Endoscopy.Generic.TwistedBox

/-! # Conic vanishing for the descended twisted character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered
open scoped _root_.Topology
universe g h u v

/-- Every local Fourier extension of the normalized descent vanishes on
sufficiently dilated cosets off the restricted invariant fiber. -/
def TwistedConicStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {M Y : Type} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    [TopologicalSpace M] [IsModuleTopology F M] [IsTopologicalAddGroup M]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace (M × Y)] [BorelSpace (M × Y)]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    {B : LinearMap.BilinForm F (M × Y)} (hS : B.IsSymm) (hN : B.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (d : AdditiveHaarMeasure (M × Y))
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {E : Type v} [AddCommGroup E] [Module ℂ E] (π : Representation ℂ G E)
    (hπ : IsAdmissible π) (A : Module.End ℂ E)
    [DistribMulAction G (M × Y)] [SMulCommClass G F (M × Y)] [ContinuousConstSMul G (M × Y)]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] (χ : M × Y → Z) (p : Fˣ)
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (v : SchwartzBruhat G) (g : M → G) (r : OpenPartialHomeomorph (M × H) G)
    (q e : OpenPartialHomeomorph (M × Y) G) (f : OpenPartialHomeomorph Y H) (a : ℕ → Fˣ),
    let Θ := BaseChange.twistedDistribution μ π hπ A
    (∀ z y, B z (0,y) = β z.2 y) → Continuous χ → (∀ (j : G) z, χ (j • z) = χ z) →
    (∀ (j : G) z w, B (j • z) (j • w) = B z w) →
    MixedTranslation F q e →
    (∀ (j : G) z, z ∈ e.source → j • z ∈ e.source → e (j • z) = j * e z * j⁻¹) →
    0 ∈ f.source → f 0 = 1 → (0,1) ∈ r.source → (∀ z ∈ r.source, r z = g z.1 * ι z.2) →
    (∀ z ∈ q.source, z.2 ∈ f.source ∧ q z = g z.1 * ι (f z.2) * (θ (g z.1))⁻¹) →
    (∃ U ∈ 𝓝 (0 : M), Set.InjOn (fun x => g x * (θ (g x))⁻¹) U) →
    Continuous θ → Continuous ι → Function.Injective ι → (∀ m, θ (ι m) = ι m) →
    IsOpen V → 1 ∈ V → (∀ h m : H, h * m * h⁻¹ ∈ V ↔ m ∈ V) →
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P → δ ≠ 0 →
    Distribution.ofMeasure μ v = 1 → twistedDifferences μ θ ≤ LinearMap.ker Θ →
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    Tendsto (fun n => (a n : F)) atTop (𝓝 0) → π.IsIrreducible →
    ∀ Q : Distribution Y, (∀ (φ : SchwartzBruhat Y) b, InChart f φ b →
      Θ (P v b) = Q (pairingFourierSB ψ hs hn dY φ)) →
    ConicVanishing p {y : Y | χ (0,y) = χ 0} (fun n => dilateDistribution (a n) Q)

end Langlands.Endoscopy.Generic
