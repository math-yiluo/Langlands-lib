import Langlands.Representation.Jacquet.CharacterAveraging
import Langlands.Representation.Whittaker.LocalizationDual

/-! # A compact subgroup criterion for restriction of Whittaker functionals -/

namespace Langlands.Endoscopy.Outer
open Filter Whittaker
open scoped Topology

universe g r

/-- The compact subgroups conjugated by `t n` factor into growing pieces of `U`
and shrinking subgroups `B n`. The last condition excludes intertwining of the
compact character by new elements of `U` at the next level. -/
structure RodierFiltration {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (χ : U →* ℂˣ) (K : ℕ → OpenSubgroup G) (η : ∀ n, K n →* ℂˣ)
    (t : ℕ → G) where
  P : ℕ → OpenSubgroup U
  B : ℕ → Subgroup G
  compact : ∀ n, IsCompact (P n : Set U)
  grows : Monotone P
  exhausts : ∀ u : U, ∃ n, u ∈ P n
  shrinks : Antitone B
  contracts : ∀ A ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, (B n : Set G) ⊆ A
  positive : ∀ᶠ n in atTop, ∀ u : U, u ∈ P n →
    ∃ k : K n, t n * k.val * (t n)⁻¹ = u.val ∧ η n k = χ u
  opposite : ∀ᶠ n in atTop, ∀ b ∈ B n,
    ∃ k : K n, t n * k.val * (t n)⁻¹ = b ∧ η n k = 1
  factors : ∀ᶠ n in atTop, ∀ k : K n,
    ∃ u : U, u ∈ P n ∧ ∃ b ∈ B n, t n * k.val * (t n)⁻¹ = u.val * b ∧ η n k = χ u
  separates : ∀ᶠ n in atTop, ∀ u : U, u ∈ P (n + 1) → u ∉ P n →
    ∃ k l : K n, t n * k.val * (t n)⁻¹ * u.val = u.val * (t n * l.val * (t n)⁻¹) ∧
      η n k ≠ η n l

/-- The restriction map is eventually bijective for each smooth representation
with finite-dimensional Whittaker space. `S n` denotes the original compact
isotypic space, before conjugating by `t n`. -/
def RodierRestrictionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    (U : Subgroup G) (χ : U →* ℂˣ) (K : ℕ → OpenSubgroup G) (η : ∀ n, K n →* ℂˣ)
    (t : ℕ → G) (π : Representation ℂ G V) (S : ℕ → Submodule ℂ V),
    IsOpen (χ.ker : Set U) → (∀ n, IsCompact (K n : Set G)) →
    (∀ n, IsOpen ((η n).ker : Set (K n))) → Nonempty (RodierFiltration U χ K η t) →
    IsSmooth π → FiniteDimensional ℂ (functionals U χ π) →
    (∀ n v, v ∈ S n ↔ ∀ k : K n, π k.val v = (η n k : ℂ) • v) →
    ∀ᶠ n in atTop, Function.Bijective (fun ℓ : functionals U χ π =>
      ℓ.val.comp ((π (t n)).comp (S n).subtype))

end Langlands.Endoscopy.Outer
