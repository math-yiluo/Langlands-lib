import Langlands.Endoscopy.Generic.TwistedIsolation
import Langlands.Endoscopy.Tempered.HoweGermStatement

/-! # Local expansion of twisted distributions by Fourier dilation -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered
open scoped _root_.Topology

universe g h o k

/-- A bounded Fourier germ for one normalized tensor factor and finite-dimensional
restriction of its square dilates yield common coefficients for every normalized lift. -/
def TwistedHoweStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [T2Space H] [LocallyCompactSpace H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H Y] [ContinuousSMul H Y] [SMulCommClass H F Y]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (v : SchwartzBruhat G) (Θ : Distribution G)
    {O : Type o} [Fintype O] (D : CharacterGerm.{0,0,o,k} Unit Y O)
    (e : OpenPartialHomeomorph Y H) {b : ℕ} (χ : Y → Fin b → F) (t : ℕ → Fˣ) (U : Set Y),
    let T := pairingFourierSB ψ hs hn dY
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator U
    Continuous θ → Continuous ι → (∀ m, θ (ι m) = ι m) →
    IsOpen V → (∀ h m : H, h * m * h⁻¹ ∈ V ↔ m ∈ V) → IsTwistedPush μ ν θ ι V P →
    Distribution.ofMeasure μ v = 1 → twistedDifferences μ θ ≤ LinearMap.ker Θ →
    0 ∈ e.source → U ∈ 𝓝 (0 : Y) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    D.InvariantFiber (G := H) χ →
    (∃ (Q : Distribution Y) (K : Set Y), IsCompact K ∧ OrbitalSupport H K Q ∧
      (∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
        ∀ n, (dilateDistribution (t n ^ 2) Q).comp (latticeInvariantTests L).subtype ∈ W) ∧
      ∃ A ∈ 𝓝 (0 : Y), ∀ (φ : SchwartzBruhat Y) f, Function.support φ ⊆ A →
        InChart e φ f → Θ (P v f) = Q (T φ)) →
    ∃ a c, ∀ u, Distribution.ofMeasure μ u = 1 →
      TwistedGerm (D.withCoefficients a c) T (tensorLift e P u) Θ

end Langlands.Endoscopy.Generic
