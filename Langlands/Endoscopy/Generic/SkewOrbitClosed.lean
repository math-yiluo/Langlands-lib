import Langlands.HarmonicAnalysis.UnitConjugation.SeparableOrbitalPoint
import Mathlib.Analysis.Normed.Algebra.Basic

/-! # Closed skew orbits for groups of isometries -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MulAction Filter Polynomial
open scoped _root_.Topology

universe h x a f

/-- A separable annihilator ensures closedness under the isometries of a
continuous anti-involution. Only local coverage of the isometries is needed. -/
def SkewOrbitClosedStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {H : Type h} [Group H] {Y : Type x} [TopologicalSpace Y] [MulAction H Y]
    (σ : A → A) (ρ : H →* Aˣ) (i : Y → A),
    Continuous σ → σ 1 = 1 → Function.Involutive σ → (∀ a b, σ (a * b) = σ b * σ a) →
    (∀ᶠ g in 𝓝 (1 : Aˣ), σ g.val = (g⁻¹).val → g ∈ Set.range ρ) →
    Continuous i → Function.Injective i → (∀ y, σ (i y) = -i y) →
    (∀ j y, i (j • y) = (ρ j).val * i y * ((ρ j)⁻¹).val) →
    ∀ (p : F[X]), p.Separable → ∀ y, aeval (i y) p = 0 → IsClosed (orbit H y)

end Langlands.Endoscopy.Generic
