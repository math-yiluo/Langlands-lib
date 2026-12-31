import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.HarmonicAnalysis.Distribution.PrincipalProductAveraging

/-! # Character descent through principal fibers and a finite component group -/

open MeasureTheory Topology
namespace Langlands.HarmonicAnalysis.Distribution

universe u v w z

/-- A single test map for induction and descent of covariant distributions on
orbits. The action in the fiber condition is by the full group `B`, while
covariance on the slice only uses the finite-index subgroup `N`. -/
def PrincipalCharacterStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (B : Type v) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [LocallyCompactSpace B] [TotallyDisconnectedSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (X : Type w) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X]
    (Y : Type z) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (db : Measure B) [db.IsHaarMeasure] [db.IsMulRightInvariant]
    (j : B →* G) (_ : IsClosedEmbedding j)
    (N : Subgroup B) (_ : Finite (B ⧸ N))
    (ω : G →* ℂˣ) (_ : IsLocallyConstant ω)
    (α : G → X ≃ₜ X) (β : B → Y ≃ₜ Y),
    Continuous (fun p : B × Y => β p.1 p.2) → (∀ y, β 1 y = y) →
    (∀ a b y, β (a * b) y = β a (β b y)) →
    ∀ π : G × Y → X, Continuous π → IsOpenMap π → IsClosed (Set.range π) →
    (∀ k g y, π (k * g, y) = α k (π (g, y))) →
    (∀ p q, π p = π q ↔ ∃ b : B, q = (p.1 * j b, β b⁻¹ p.2)) →
    ∃ L : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y, ∀ y : Y,
      let O := Set.range fun g => π (g, y)
      let P := Set.range fun b => β b y
      let upstairs := fun T : Distribution X =>
        T ∈ supportedOn O ∧ ∀ g, pushforward (α g) T = (ω g : ℂ) • T
      let downstairs := fun S : Distribution Y =>
        S ∈ supportedOn P ∧ ∀ b ∈ N, pushforward (β b) S = (ω (j b) : ℂ) • S
      (∀ S, downstairs S → upstairs (S.comp L)) ∧
      (∀ T, upstairs T → ∃ S, downstairs S ∧ T = S.comp L)

#check PrincipalCharacterStatement

end Langlands.HarmonicAnalysis.Distribution
