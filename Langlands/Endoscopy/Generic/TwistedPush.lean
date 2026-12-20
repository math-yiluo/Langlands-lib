import Langlands.Endoscopy.Generic.TwistedNorm
import Langlands.HarmonicAnalysis.Distribution.Haar

/-! # Descent of tensor tests under twisted conjugation -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction

universe g h

/-- The twisted conjugation used for pullback of tests on `G θ`. -/
def twistedTranslation {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (a : G) : G ≃ₜ G :=
  (Homeomorph.mulLeft a).trans (Homeomorph.mulRight (θ a)⁻¹)

/-- The adjoint integral identity for the pushforward of tensor tests on
`G × V` by `(a,m) ↦ a ι(m) θ(a)⁻¹`. Tests on `H` are restricted to `V`. -/
def IsTwistedPush {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (μ : Measure G) (ν : Measure H) (θ : MulAut G) (ι : H →* G) (V : Set H)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G) : Prop :=
  ∀ u b (k : SchwartzBruhat G), (∫ x, P u b x * k x ∂μ) =
    ∫ a, u a * (∫ m, V.indicator (fun y => b y * k (a * ι y * (θ a)⁻¹)) m ∂ν) ∂μ

/-- A comparison in the quotient of group tests by twisted conjugation
differences. The scalar is obtained by comparing the two Haar masses. -/
def TwistedPushStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G),
    Continuous θ → Continuous ι → (∀ m, θ (ι m) = ι m) →
    IsOpen V → (∀ h m : H, h * m * h⁻¹ ∈ V ↔ m ∈ V) → IsTwistedPush μ ν θ ι V P →
    ∀ (u v : SchwartzBruhat G) (b b' : SchwartzBruhat H) (a : G) (f : SchwartzBruhat G) (d : ℂ),
      Distribution.ofMeasure μ u = 1 → d * Distribution.ofMeasure μ v = 1 →
      P v b' = pullback (twistedTranslation θ a) f →
      (∀ D : Distribution H, D.IsConjugationInvariant → D b' = D b) →
      P u b - d • f ∈ twistedDifferences μ θ

end Langlands.Endoscopy.Generic
