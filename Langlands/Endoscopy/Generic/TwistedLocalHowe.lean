import Langlands.Endoscopy.Generic.TwistedIsolation
import Langlands.Endoscopy.Tempered.LocalHoweStatement

/-! # Twisted expansion from local Fourier bounds -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered
open scoped _root_.Topology

universe g h o k

/-- Concentration and a finite restriction bound for local Fourier extensions
of one descent suffice for common coefficients on all normalized lifts. -/
def TwistedLocalHoweStatement : Prop :=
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
    (e : OpenPartialHomeomorph Y H) (N : Set Y) (t : ℕ → Fˣ),
    let T := pairingFourierSB ψ hs hn dY
    letI := t2Space_of_finiteDimensional F Y
    Continuous θ → Continuous ι → (∀ m, θ (ι m) = ι m) →
    IsOpen V → (∀ h m : H, h * m * h⁻¹ ∈ V ↔ m ∈ V) → IsTwistedPush μ ν θ ι V P →
    Distribution.ofMeasure μ v = 1 → twistedDifferences μ θ ≤ LinearMap.ker Θ →
    0 ∈ e.source → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    (∀ (g : H) y, y ∈ e.source → g • y ∈ e.source → e (g • y) = g * e y * g⁻¹) →
    (∀ (g : H) x y, β (g • x) (g • y) = β x y) →
    (∀ g : H, MeasurePreserving (Homeomorph.smul g) dY.measure dY.measure) →
    D.FiniteCone H N → (∀ a, SquareHomogeneous F (D.regular a) D.dim) →
    (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) →
    (∀ Q : Distribution Y, (∀ (φ : SchwartzBruhat Y) b, InChart e φ b → Θ (P v b) = Q (T φ)) →
      let R n := dilateDistribution (t n ^ 2) Q
      LatticeInvariance H R → LocalHoweBounds N R) →
    ∃ a c, ∀ u, Distribution.ofMeasure μ u = 1 →
      TwistedGerm (D.withCoefficients a c) T (tensorLift e P u) Θ

end Langlands.Endoscopy.Generic
