import Langlands.Endoscopy.Weighted.RegularSupport

/-! # Vanishing of the transferred sum for noncompact or unmatched parameters

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1 (1), p. 147,
and the first paragraph of the proof of the proposition of §5.4, p. 152.
-/

namespace Langlands.Endoscopy.Weighted

universe u v w

/-- The two vanishing cases of W4 §§5.1 and 5.4. The transferred sum runs over
representatives `δ` of the rational Levi classes in the matching locus of the
parameter `γ`. `unit` is the twisted hyperspecial coset `K̃` and `compact` the
compact elements; `K̃` consists of compact elements and compactness is invariant
under conjugation. Each integral `J r` vanishes when the `G`-conjugacy class of
`δ r` does not meet `K̃`.

`compactMatch` says that a compact element of the locus forces `γ` to be compact
(Lemma 5.7 (i) of the source's reference [9]); `matchDiagram` says that a
nonempty locus forces the existence of a diagram (Lemma 3.2 of [9]). Then the
transferred sum vanishes if `γ` is not compact, and if there is no diagram. -/
def MatchingVanishingStatement : Prop :=
  ∀ {G : Type u} {X : Type v} {R : Type w} [Group G] [Fintype R]
    (B : TwistedSpace G X) (M : Subgroup G) (locus : Set X) (δ : R → X)
    (connected : R → Subgroup G) (Δ J : R → ℂ) (unit compact : Set X)
    (γCompact diagram : Prop),
    MatchingRepresentatives B M locus δ →
    unit ⊆ compact →
    (∀ (g : G) (x : X), B.conj g x ∈ compact → x ∈ compact) →
    (∀ r, (∀ g : G, B.conj g (δ r) ∉ unit) → J r = 0) →
    (∀ x ∈ locus, x ∈ compact → γCompact) →
    ((∃ x, x ∈ locus) → diagram) →
    (¬ γCompact → transferredRegularSum B δ connected Δ J = 0) ∧
      (¬ diagram → transferredRegularSum B δ connected Δ J = 0)

end Langlands.Endoscopy.Weighted
