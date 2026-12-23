import Langlands.Endoscopy.Weighted.FilteredPole
import Langlands.Endoscopy.Weighted.RaoHeights

/-! # Transport of a pole on the Levi orbit -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The coordinate on the rank-one block of the radical may vary along
the Levi quotient. In these coordinates the displacement and the vector
before the linear change of frame are fixed. -/
def ParabolicMotion.WallCoordinates
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {F : Type t} [NontriviallyNormedField F] [MeasurableSpace F] {I : Type} [Fintype I]
    {S : Finset (I → ℤ)} {δ : Torus F I → ℝ≥0}
    (N : ParabolicMotion B C A H (𝓝[positions F S] 1) δ) (χ : Torus F I → F)
    {n : ℕ} {κ : Type} [Fintype κ] (Δ : F → (Fin n → F) → Fin n → F)
    (f : (Fin n → F) → κ → F) (s : ℝ) (h : G → ℝ) : Prop :=
  ∃ (η : Measure F) (_ : SigmaFinite η) (_ : NullSingletonClass η)
    (z : LeftQuotient A → N.D.P.U → Fin n → F)
    (τ : LeftQuotient A → (κ → F) ≃ₗ[F] (κ → F)),
    Measurable (Function.uncurry z) ∧ (∀ v, Measurable fun x => τ x v) ∧
    (∀ᵐ x ∂N.D.l.ν, QuasiMeasurePreserving (z x) N.D.P.du (Measure.pi fun _ => η)) ∧
    ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ x ∂N.D.product,
      z x.1 (N.D.change (N.p b) (N.hl b) x).2.1 = Δ (χ b - 1) (z x.1 x.2.1) ∧
      h x.2.1.val = ‖τ x.1 (f (z x.1 x.2.1))‖ ^ s

/-- A pole at a single fixed Levi representative gives the polynomial
ratio with the same order on almost every Levi fiber. -/
def TransportPoleStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {F : Type t} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {I : Type} [Fintype I] {S : Finset (I → ℤ)} {δ : Torus F I → ℝ≥0}
    (N : ParabolicMotion B C A H (𝓝[positions F S] 1) δ) (χ : Torus F I → F),
    Tendsto χ (𝓝[positions F S] 1) (𝓝 1) → (∀ᶠ b in 𝓝[positions F S] 1, χ b ≠ 1) →
    ∀ {n : ℕ} {κ : Type} [Fintype κ] (Δ : F → (Fin n → F) → Fin n → F)
    (f : (Fin n → F) → κ → F) (k d : ℕ) (s : ℝ) (h : G → ℝ),
    RankOne.Pole Δ f k → (d : ℝ) = (k : ℝ) * s → N.WallCoordinates χ Δ f s h →
    N.WallRatio χ d h

end Langlands.Endoscopy.Weighted.Unramified
