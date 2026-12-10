# Elliptic Cartan subgroups, and a reduction of part (a′) of the discrete series character formula

Let `R : RealReductiveGroup 𝔸 G`, with `⁰G = R.zeroGroup`, Lie algebra `𝔤`, `⁰𝔤` the Lie algebra
of `⁰G`, `K` the maximal compact subgroup and `𝔤 = 𝔨 ⊕ 𝔭` the Cartan decomposition. Let `𝔥` be
an *elliptic* Cartan subalgebra (`IsEllipticCartan`: θ-stable, with `𝔥 ∩ 𝔭` equal to the split
central part `𝔞_G`), and `B = R.cartanSubgroup 𝔥` the centralizer of `𝔥` in `⁰G`. Let
`𝔱 = 𝔥 ∩ ⁰𝔤`. When `⁰G` is connected, which is the setting of the first two statements below
and of part (a′), `𝔱` is a compact Cartan subalgebra of `⁰𝔤`, contained in `𝔨`, and
`𝔥 = 𝔱 ⊕ 𝔞_G`. Some hypothesis of this kind is needed: for the split group `O(1,1)`, realized
as the transpose-stable matrices preserving the symmetric form with zero diagonal and
off-diagonal entries `1`, every real character has square `1`, so `⁰G = G` is disconnected,
and its Lie algebra `𝔥 = ℝ·diag(1, −1)` is an elliptic Cartan subalgebra with
`𝔥 ∩ ⁰𝔤 = 𝔥 = 𝔭 = 𝔞_G` while `𝔨 = 0`.

The module `DiscreteSeriesCartanParameterReductionStatement` states three facts about `𝔥` and
`B`, which come from the structure theory of compact connected Lie groups, and states that they
imply part (a′) of the character formula of the discrete series on a compact Cartan subgroup.

## The three facts

- `EllipticCartanSubgroupExpStatement R`: if `⁰G` is connected, every `b ∈ B` is `exp Y` for some
  `Y ∈ 𝔥 ∩ ⁰𝔤` (`cartanZeroExp`). Thus `B = exp 𝔱` is a torus.

  *Source.* Knapp 1986, Theorem 4.19, printed p. 86 (the exponential map of a compact connected
  Lie group is onto), and Corollary 4.23, printed p. 87 (a maximal torus of a compact connected
  Lie group is its own centralizer). They apply as follows. Write `b = k exp X` with `k ∈ K`,
  `X ∈ 𝔭 ∩ ⁰𝔤` (Cartan decomposition of `⁰G`). As `θ` fixes `𝔱 ⊆ 𝔨`, `θ(b) = k exp(−X)` also
  centralizes `𝔱`, so `exp(2X)` does, hence `[X, 𝔱] = 0`, and `X ∈ 𝔥 ∩ 𝔭 ∩ ⁰𝔤 = 𝔞_G ∩ ⁰𝔤 = 0`.
  So `b` lies in the centralizer in `K` of `𝔱`, which is a maximal abelian subalgebra of `𝔨`.
  If `⁰G` is connected, so is `K`, and this centralizer is the maximal torus `exp 𝔱` of `K`.

- `EllipticCartanWeylSignStatement R`: if `⁰G` is connected, `P` is a positive system of the
  roots of `𝔥`, `n` lies in the normalizer of `B` in `⁰G`, `Ad(n)` maps `𝔥` into itself and
  `P' = n · P` (`IsConjugatePositiveSystem`), then the imaginary signature
  `ε_I(P, P') = (−1)^{#{α ∈ P' \ P imaginary}}` (`imaginarySignature`) equals
  `det(Ad(n)|_𝔥)`.

  *Source.* All roots of `𝔥` are imaginary, so `ε_I(P, P') = (−1)^{#(P' \ P)}`. For connected
  `⁰G` the normalizer of `B` lies in `K`: if `n = k exp X` normalizes `B`, so does `θ(n)`, hence
  so does `exp(2X)`; `Ad(exp 2X)` is positive definite and preserves `𝔱`, so every `exp(2sX)`,
  `s ∈ ℝ`, normalizes the torus `B`, and since the automorphisms of a torus form a discrete group
  they centralize it, which forces `X = 0` as above. So `Ad(n)` acts on `𝔱` by an element `w` of
  the Weyl group of the compact connected group `K` with respect to its maximal torus `B`; by
  Knapp 1986, Theorem 4.41, printed p. 101, `w` is in the Weyl
  group of the compact roots, which is contained in the Weyl group `W(Δ)` of the roots of
  `(𝔤_ℂ, 𝔥_ℂ)` restricted to `𝔱`. For `w ∈ W(Δ)`, `det w = (−1)^{l(w)}` with
  `l(w) = #{α ∈ P : wα ∉ P} = #(wP \ P)` (Knapp 1986, Proposition 4.9, printed p. 79, and
  Proposition 4.11, printed p. 81). Finally `Ad(n)` is the identity on `𝔞_G`, so
  `det(Ad(n)|_𝔥) = det(Ad(n)|_𝔱)`.

- `CartanRootSpaceFinrankStatement R`: for a θ-stable Cartan subalgebra `𝔥`
  (`IsThetaStableCartan`), the root space `𝔤_α ⊆ 𝔤_ℂ` (`cartanRootSpace`) of every root `α`
  (`IsCartanRoot`) has complex dimension `1` (Wallach 1988, 0.2.1 (2), printed p. 5). The root
  character `cartanRootCharacter` is the determinant of `Ad(h)` on `𝔤_α`; this statement makes it
  the scalar by which `Ad(h)` acts there.

## The reduction

`DiscreteSeriesCartanParameterNumeratorReductionStatement R` asserts that, for the given `R`, the
three statements above imply `DiscreteSeriesCartanParameterNumeratorStatement R`, part (a′) of
`DiscreteSeriesCartanCharacterStatement` (module `DiscreteSeriesCartanCharacterReductionStatement`).

The point of the reduction is the following. The definition `IsDiscreteSeriesOfParameter` of the
discrete series of a regular parameter `λ₀` on a compact Cartan subalgebra `𝔱` of `⁰𝔤` asserts
Harish-Chandra's formula (Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986,
Theorem 12.7, printed p. 436) on the centralizer `B₀` of `𝔱` in the identity component of `⁰G`,
in the form `IsDiscreteSeriesCharacterFormula`: a sum over the Weyl group of characters `ξ_w` of
`B₀`, each prescribed only on `exp 𝔱` by its differential `n · λ₀ − ρ`, with the signs
`det(Ad(n)|_𝔱)`. Part (a′) writes the same character on the ρ-cover of `B` as an alternating sum of
the Weyl translates `w · η` of one genuine character `η`, with the signs `ε_I(w)`. Passing from one
form to the other uses exactly the three facts:

- `EllipticCartanSubgroupExpStatement` shows that `B = B₀` is the torus `exp 𝔱`, so that a
  character of `B` is determined by its differential. Here `ρ = ρ_{P₀}` for the positive system
  `P₀` of `λ₀`, and the Weyl translate `w · ξ_1` has differential `wλ₀ − wρ`, not the
  prescribed `wλ₀ − ρ` (for `SU(2)` and `λ₀ = ρ`, `ξ_1` is trivial while `ξ_s` has differential
  `−2ρ`). The ordinary character `χ_{wρ−ρ} = ∏_{α ∈ wP₀ ∖ P₀} ξ_α` has differential `wρ − ρ`, so
  comparing differentials gives `ξ_w = χ_{wρ−ρ} · (w · ξ_1)`. On the ρ-cover of `P₀`, the
  genuine character `η(b, z) = z ξ_1(b)` has the cover translate (`rhoCoverWeylTranslate`)
  `(w · η)(b, z) = z ξ_w(b)`, because the cover transfer from `P₀` to `wP₀` multiplies the
  cover coordinate by exactly `∏_{α ∈ wP₀ ∖ P₀} ξ_α`. For another positive system `P`, the
  same transfer from `P₀` to `P` changes the Weyl denominator by the factor `ε_I(P₀, P)`, one
  sign for each root factor `1 − ξ_α⁻¹` replaced by `1 − ξ_α`;
- `EllipticCartanWeylSignStatement` identifies the signs `det(Ad(n)|_𝔱)` with `ε_I(w)`;
- `CartanRootSpaceFinrankStatement` identifies the scalar `ζ_α` by which `B` acts on the root
  space of `−α` in `IsDiscreteSeriesCharacterFormula` with the root character `ξ_{−α} = ξ_α⁻¹`.

The rest is the comparison of `R` with the real reductive structure `R₀ = R.zeroReductive hR` on
`⁰G`: of their regular character functions, Lie algebras, roots, regular elements and of the
integer `q = ½ dim(⁰G/K)`.

## References

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986.
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988.
