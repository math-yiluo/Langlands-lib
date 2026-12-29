import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic

/-!
# Spherical Hecke eigencharacters without Haar measures

Let `G` be a group acting on a complex vector space `V` through `act`, `K ≤ G` a subgroup and
`g ∈ G`. When `K` is compact open in a totally disconnected group, the double coset `KgK` is a
finite union of left cosets `hK`. For a `K`-fixed vector `x`, the convolution with the
characteristic function of `KgK` (with `vol K = 1`) is the finite sum
`∑_{hK ⊆ KgK} act h x`. This module records that sum (`sphericalHeckeSum`) and its scalar analogue
(`sphericalHeckeValue`), and defines the eigencharacter relation `HasSphericalEigencharacter`.

The relation says that the Hecke operators act on the `K`-fixed vectors of a set `P` by the
scalars of the unramified principal series attached to a function `θ` on a subgroup `B`. Let
`Φ : G → ℂ` satisfy `Φ(bk) = θ(b)` for `b ∈ B`, `k ∈ K`. When `G = BK` and `θ` is a character of
`B` trivial on `B ∩ K` (twisted by `δ_B^{1/2}`), `Φ` is the normalized spherical vector of the
induced representation. Its Hecke eigenvalue for `KgK` is `∑_{hK ⊆ KgK} Φ(h)`: this is the
Satake transform of the characteristic function of `KgK` at `θ` (W. Casselman, *The unramified
principal series of p-adic groups I*, Compositio Math. 40 (1980); B. Gross, *On the Satake
isomorphism*, 1998).
-/

noncomputable section

namespace Langlands.Global

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The left cosets `hK` contained in the double coset `KgK`, as a subset of `G ⧸ K`. -/
def doubleCosetCosets (K : Subgroup G) (g : G) : Set (G ⧸ K) :=
  {c | ∃ k ∈ K, ((k * g : G) : G ⧸ K) = c}

/-- The spherical Hecke operator of the double coset `KgK` applied to `x`:
`∑_{hK ⊆ KgK} act h x`, with representatives `h` chosen by `Quotient.out`. On `K`-fixed vectors
the sum does not depend on the representatives, and it is a finite sum when `KgK/K` is finite. -/
def sphericalHeckeSum (act : G → V → V) (K : Subgroup G) (g : G) (x : V) : V :=
  ∑ᶠ (c : G ⧸ K) (_ : c ∈ doubleCosetCosets K g), act c.out x

/-- The scalar analogue `∑_{hK ⊆ KgK} Φ h` of `sphericalHeckeSum`, for a function `Φ : G → ℂ`. -/
def sphericalHeckeValue (Φ : G → ℂ) (K : Subgroup G) (g : G) : ℂ :=
  ∑ᶠ (c : G ⧸ K) (_ : c ∈ doubleCosetCosets K g), Φ c.out

/-- **Spherical eigencharacter.** The set `P ⊆ V` has *spherical Hecke eigencharacter* `θ`
(relative to `K` and `B`) when

1. some nonzero `x ∈ P` is fixed by `act k` for every `k ∈ K`;
2. there is `Φ : G → ℂ` with `Φ (b * k) = θ b` for all `b ∈ B`, `k ∈ K`, such that every
   `K`-fixed `x ∈ P` satisfies `sphericalHeckeSum act K g x = sphericalHeckeValue Φ K g • x` for
   every `g ∈ G`. -/
def HasSphericalEigencharacter (act : G → V → V) (K B : Subgroup G) (θ : G → ℂ) (P : Set V) :
    Prop :=
  (∃ x ∈ P, x ≠ 0 ∧ ∀ k ∈ K, act k x = x) ∧
    ∃ Φ : G → ℂ, (∀ b ∈ B, ∀ k ∈ K, Φ (b * k) = θ b) ∧
      ∀ x ∈ P, (∀ k ∈ K, act k x = x) → ∀ g : G,
        sphericalHeckeSum act K g x = sphericalHeckeValue Φ K g • x

end Langlands.Global
