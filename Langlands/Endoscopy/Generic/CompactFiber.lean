import Langlands.Endoscopy.Generic.TwistedPush

/-! # Haar fibers and weighted compact tests for twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction

universe g h

/-- Support and integration along the twisted conjugation fibers. The factor
`δ` is the absolute determinant on the moving directions. -/
def TwistedFibers {G : Type g} [Group G] [TopologicalSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (ν : Measure H) (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G) : Prop :=
  ∀ u b,
    (∀ y ∈ Function.support (P u b), ∃ g ∈ Function.support u, ∃ m ∈ Function.support b,
      m ∈ V ∧ g * ι m * (θ g)⁻¹ = y) ∧
    ∀ (g : G) (m : H), m ∈ V → P u b (g * ι m * (θ g)⁻¹) =
      (δ : ℂ)⁻¹ * ∫ j, u (g * ι j) * b (j⁻¹ * m * j) ∂ν

/-- The image of the compact neighborhood fills the indicated twisted
translate, and the fiber integral gives the weighted compact character test. -/
def CompactFiberStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (J : OpenSubgroup G) (C : CompactType μ) (c : CompactType ν) (a : G),
    let A := twistedTranslation θ a
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P →
    (∀ m, θ (ι m) = ι m) → IsCompact (J : Set G) → (c.K : Set H) ⊆ V → (∀ m, ι m ∈ J ↔ m ∈ c.K) →
    μ.real (C.K : Set G) = δ * μ.real (J : Set G) →
    (∀ g ∈ J, ∀ m ∈ c.K, A (g * ι m * (θ g)⁻¹) ∈ C.K) →
    (∀ y : G, A y ∈ C.K ↔ ∃ g ∈ J, ∃ m ∈ c.K, g * ι m * (θ g)⁻¹ = y) ∧
    ∀ w : G → ℂ, IsLocallyConstant w →
      (∀ (g : G) (_ : g ∈ J) (m : c.K) (k : C.K),
        A (g * ι m * (θ g)⁻¹) = k.val → (C.η k : ℂ)⁻¹ = w g * (c.η m : ℂ)⁻¹) →
      ∃ v : SchwartzBruhat G,
        Distribution.ofMeasure μ v = (μ.real (J : Set G) : ℂ)⁻¹ * ∫ g in (J : Set G), w g ∂μ ∧
        P v c.f = pullback A C.f

end Langlands.Endoscopy.Generic
