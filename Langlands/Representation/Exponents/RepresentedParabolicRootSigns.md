# Dynamic parabolics of cocharacters of a split torus inside a maximal split torus

This module proves group-theoretic lemmas used for the implication (i) ⇒ (iii) of the
Theorem of Renard 2026, VI.5.4 (printed pp.173–175 / PDF pp.179–181). They link the gallery combinatorics of
module `RepresentedParabolicGallery` to the dynamic parabolics of cocharacters. The
statements are internal: Renard argues with Weyl elements and standard parabolics instead.
Every result is proved; nothing is assumed.

## Setting

`k` is a field, `G` a group scheme over `k`, `i : T → G` a homomorphism from a commutative
group scheme `T`, and `f : A → T` a homomorphism of commutative group schemes. In the
application `G` is connected reductive, `i` is a maximal split torus
(`IsMaximalSplitTorus i`), and `A` is the split component of a Levi, mapped into `T`.

- For a character `α` of `T`, `rootFunctional f α` is the additive map
  `ν ↦ ⟨α, ν ≫ f⟩` on the cocharacter lattice of `A` (`latticePairing`).
  `rootFunctional_neg` gives `rootFunctional f (-α) = -rootFunctional f α`.
- `rootFunctionals f i hfin`: given finiteness of the relative roots `relativeRoots i`,
  the finite set of the nonzero restrictions `rootFunctional f α` with
  `α ∈ relativeRoots i`. `mem_rootFunctionals` characterizes membership and
  `rootFunctional_eq_zero_or_mem` says each relative root restricts to zero or to a
  member.
- `rootCocharacter i f ν = groupHom (ν ≫ f) ≫ i`: the cocharacter of `G` given by a
  cocharacter `ν` of `A`.

## Results

Assume `hG : IsConnectedReductive G` and `hi : IsMaximalSplitTorus i`, and let
`F = rootFunctionals f i hfin`. Write `P(ν)`, `U(ν)` and `Z(ν)` for the dynamic parabolic,
contracting subgroup and centralizer (`Dynamic.parabolic`, `Dynamic.unipotent`,
`Dynamic.centralizer`) of `rootCocharacter i f ν`.

- `neg_mem_rootFunctionals`: `F` is closed under negation.
- `parabolic_le_of_signs` and `signs_of_parabolic_le`: `P(ζ) ≤ P(η)` if and only if every
  `g ∈ F` with `0 ≤ g ζ` has `0 ≤ g η`.
- `unipotent_le_of_signs`: if every `g ∈ F` with `0 < g ζ` has `0 < g η`, then
  `U(ζ) ≤ U(η)`.
- `centralizer_le_of_signs`: if every `g ∈ F` with `g ζ = 0` has `g η = 0`, then
  `Z(ζ) ≤ Z(η)`.
- `parabolic_eq_of_samePattern`: regular `x`, `y` (no member of `F` vanishes) with the
  same sign pattern (`SamePattern F x y`) have `P(x) = P(y)`.
- `centralizer_eq_of_isRegular`: regular `x`, `y` have `Z(x) = Z(y)`.
- `isRegular_of_centralizer_le`: if `Z(ν₀) ≤ Z(μ)` for every cocharacter `μ` of `A`, then
  `ν₀` is regular.

## Proof

1. Negation: the published `relativeRootNegation` gives `-α ∈ relativeRoots i` for
   `α ∈ relativeRoots i`.
2. The two parabolic statements and the unipotent statement are the published
   `relativeRootSignInclusions` (applied to the cocharacters `ζ ≫ f` and `η ≫ f` of `T`).
   A relative root whose restriction is zero satisfies its sign condition trivially, and
   every other relative root restricts to a member of `F`.
3. The centralizer statement is the published `dynamicCentralizer_le_of_root_zero_imp`
   with `dynamicConnected` (using the smoothness and connectedness of `G` and that a
   maximal split torus is a split subtorus).
4. Same pattern: each implication `0 ≤ g x → 0 ≤ g y` holds because `g x ≠ 0` for
   regular `x`; antisymmetry gives equality. Regular centralizers: the vanishing condition
   is empty.
5. Regularity from centralizers. Suppose `g ∈ F` and `g ν₀ = 0`. As `g ≠ 0` and `g` is
   additive, some `μ` has `0 < g μ`. Choose `K` larger than all `|h μ|`, `h ∈ F`
   (`exists_bound` from `RepresentedParabolicGallery`) and put `η = K • ν₀ + μ`. Every
   `h ∈ F` positive at `ν₀` is positive at `η` (`pos_iff_of_abs_lt`), so `U(ν₀) ≤ U(η)`;
   with `Z(ν₀) ≤ Z(η)` the published
   `Dynamic.parabolic_le_of_unipotent_le_of_centralizer_le` gives `P(ν₀) ≤ P(η)`. The
   sign criterion applied to `-g ∈ F`, with `-g ν₀ = 0`, gives `0 ≤ -g η = -g μ`,
   contradicting `0 < g μ`.
