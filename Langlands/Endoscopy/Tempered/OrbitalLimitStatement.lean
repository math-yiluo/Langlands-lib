import Langlands.Endoscopy.Tempered.GermDilationStatement
import Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning

/-! # Limits of invariant orbital distributions under a contracting shift -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.Distribution MulAction Filter

universe g y i o k

/-- A closed set of finitely many orbits. Each has an invariant distribution
among the given regular and lower terms with support the whole orbit closure. -/
def CharacterGerm.FiniteCone {I : Type i} {Y : Type y} [TopologicalSpace Y] [T2Space Y]
    {O : Type o} (D : CharacterGerm.{i,y,o,k} I Y O) (G : Type g) [Group G]
    [MulAction G Y] [ContinuousConstSMul G Y] (N : Set Y) : Prop :=
  IsClosed N ∧ ∃ (s : Finset Y) (L : Y → Distribution Y),
    N = ⋃ x ∈ s, orbit G x ∧ ∀ x ∈ s,
      L x ∈ Set.range D.regular ∪ Set.range D.lower ∧
      L x ∈ supportedOn (closure (orbit G x)) ∧ orbit G x ⊆ support (L x) ∧
      ∀ g : G, pushforward (Homeomorph.smul g) (L x) = L x

/-- A sequence of invariant distributions concentrates on `N` if it
ultimately misses each compact set disjoint from `N`. -/
def Concentrates {Y : Type y} [TopologicalSpace Y] (G : Type g) [Group G]
    [MulAction G Y] [ContinuousConstSMul G Y] (N : Set Y) (R : ℕ → Distribution Y) : Prop :=
  (∀ n (g : G), pushforward (Homeomorph.smul g) (R n) = R n) ∧
  ∀ K : Set Y, IsCompact K → Disjoint K N → ∀ᶠ n in atTop, R n ∈ supportedOn Kᶜ

/-- The regular limit is determined on one isolating test per regular orbit.
The shift on tests fixes the regular distributions and contracts the others. -/
def OrbitalLimitStatement : Prop :=
  ∀ (G : Type g) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {I : Type i} {O : Type o} [Fintype O] (D : CharacterGerm.{i,y,o,k} I Y O)
    (N : Set Y) (R : ℕ → Distribution Y) (σ : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y)
    (c : D.K → ℂ) (Δ : O → ℂ),
    D.FiniteCone G N → Concentrates G N R →
    (∀ n φ, R (n + 1) φ = R n (σ φ)) →
    (∀ r φ, D.regular r (σ φ) = D.regular r φ) →
    (∀ b, ‖c b‖ < 1 ∧ ∀ φ, D.lower b (σ φ) = c b * D.lower b φ) →
    (∀ r, ∃ φ, D.regular r φ = 1 ∧ (∀ s, s ≠ r → D.regular s φ = 0) ∧
      Tendsto (fun n => R n φ) atTop (𝓝 (Δ r))) →
    ∀ φ, Tendsto (fun n => R n φ) atTop (𝓝 (∑ r, Δ r * D.regular r φ))

end Langlands.Endoscopy.Tempered
