import Langlands.Endoscopy.TwistedSpace

/-! # Conjugacy classes of Levi elements meeting a twisted unit coset

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4 (1), p. 153.
-/

namespace Langlands.Endoscopy.Weighted

universe u v

/-- The coset `H·origin` of a subgroup `H` in a twisted space, such as the
twisted compact coset `K̃ = K·origin` or the Levi component `M̃ = M·origin`. -/
def twistedCoset {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)
    (H : Subgroup G) (origin : X) : Set X :=
  (fun h => B.left h origin) '' (H : Set G)

/-- W4 §5.4 (1), in a form for groups. Let `K̃ = K·origin`, `M̃ = M·origin` and
`K̃_M = (K ∩ M)·origin`, where `origin` normalizes `K`, `M` and `U`, the group
`M` normalizes `U`, `G = K U M` and `K` is in good position: `u m ∈ K` with
`u ∈ U`, `m ∈ M` forces `m ∈ K`. Let `δ₀ ∈ M̃` be such that every conjugate of
`δ` lying in `K̃` has the conjugate of `δ₀` by the same element in `K̃`. If the
`G`-conjugacy class of `δ` meets `K̃`, then the `M`-conjugacy class of `δ₀`
meets `K̃_M`. For `δ₀ = δ_{p'}` this is the source's assertion; `δ₀ = δ` is
allowed. -/
def LeviUnitClassStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X) (K U M : Subgroup G)
    (origin : X),
    B.right origin '' (K : Set G) ⊆ twistedCoset B K origin →
    B.right origin '' (U : Set G) ⊆ twistedCoset B U origin →
    B.right origin '' (M : Set G) ⊆ twistedCoset B M origin →
    (∀ m ∈ M, ∀ u ∈ U, m * u * m⁻¹ ∈ U) →
    (∀ g : G, ∃ k ∈ K, ∃ u ∈ U, ∃ m ∈ M, g = k * u * m) →
    (∀ u ∈ U, ∀ m ∈ M, u * m ∈ K → m ∈ K) →
    ∀ δ δ₀ : X, δ₀ ∈ twistedCoset B M origin →
      (∀ g : G, B.conj g δ ∈ twistedCoset B K origin →
        B.conj g δ₀ ∈ twistedCoset B K origin) →
      (∃ g : G, B.conj g δ ∈ twistedCoset B K origin) →
      ∃ m ∈ M, B.conj m δ₀ ∈ twistedCoset B (K ⊓ M) origin

end Langlands.Endoscopy.Weighted
