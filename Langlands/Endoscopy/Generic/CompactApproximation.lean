import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.Representation.Whittaker.Algebraic

/-! # Approximating a Whittaker character by compact types -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Hecke MeasureTheory Filter Whittaker

universe g v

/-- A compact type and its normalized inverse character test. -/
structure CompactType {G : Type g} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) where
  K : OpenSubgroup G
  compact : IsCompact (K : Set G)
  η : K →* ℂˣ
  f : SchwartzBruhat G
  on_group : ∀ k : K, f k = (μ.real (K : Set G) : ℂ)⁻¹ * (η k : ℂ)⁻¹
  off_group : ∀ k : G, k ∉ K → f k = 0

namespace CompactType
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The character isotypic subspace. -/
def space (C : CompactType μ) (ρ : Representation ℂ G V) : Submodule ℂ V where
  carrier := {v | ∀ k : C.K, ρ k v = (C.η k : ℂ) • v}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw k
    rw [map_add, hv k, hw k, smul_add]
  smul_mem' := by
    intro a v hv k
    rw [map_smul, hv k, smul_comm]

/-- The types eventually agree with the character on each element of `U`
and are supported in `U` times arbitrarily small open subgroups. -/
def Approximates (C : ℕ → CompactType μ) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  (∀ u : U, ∀ᶠ n in atTop, ∃ k : (C n).K, (k : G) = u ∧ (C n).η k = χ u) ∧
  ∀ H : OpenSubgroup G, ∀ᶠ n in atTop, ∀ k : (C n).K,
    ∃ (u : U) (h : H), (k : G) = u.val * h.val ∧ (C n).η k = χ u

/-- Factorization of intermediate compact types, and the triple convolution
identity at consecutive levels. Both conditions are independent of `ρ`. -/
def Stable (C : ℕ → CompactType μ) : Prop :=
  ∀ᶠ n in atTop,
    (∀ m ≥ n, ∀ l ≥ m, ∀ k : (C m).K,
      ∃ (u : (C l).K) (h : (C n).K), (k : G) = u.val * h.val ∧
        (C m).η k = (C l).η u * (C n).η h) ∧
    ∃ a : ℂ, a ≠ 0 ∧
      TestFunction.convolution μ (C n).f (TestFunction.convolution μ (C (n+1)).f (C n).f) =
        a • (C n).f

end CompactType

/-- Separation of the compact types and eventual recovery of all Whittaker
functional values on each fixed vector. -/
def CompactApproximationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U : Subgroup G) (χ : U →* ℂˣ) (C : ℕ → CompactType μ),
    CompactType.Approximates C U χ → CompactType.Stable C →
    (∀ n v, integratedAction μ ρ hρ (C n).f v ∈ (C n).space ρ) ∧
    (∀ n v, v ∈ (C n).space ρ → integratedAction μ ρ hρ (C n).f v = v) ∧
    (∀ᶠ n in atTop, ∀ v ∈ (C n).space ρ,
      (∀ ℓ : functionals U χ ρ, ℓ.val v = 0) → v = 0) ∧
    ∀ v, ∀ᶠ n in atTop, ∀ ℓ : functionals U χ ρ,
      ℓ.val (integratedAction μ ρ hρ (C n).f v) = ℓ.val v

end Langlands.Endoscopy.Generic
