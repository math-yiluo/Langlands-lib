# Normalized cocharacters of `sl₂`-triples over an algebraically closed field

Module `Langlands.Endoscopy.Weighted.GeometricSl2Cocharacter`. It states two results over
an algebraically closed field: an `sl₂`-triple integrates to a cocharacter with bounded
weights (`GeometricSl2CocharacterExistenceStatement`), and that cocharacter is unique once it
is normalized by the characters of the group (`GeometricSl2CocharacterUniquenessStatement`).
The file states both and proves neither.

## The predicate `IsNormalizedSl2Cocharacter`

Let `K` be a field, `G` a group scheme over `Spec K` with affine structure morphism, and
`H, X ∈ Lie(G)` (elements of `Additive (lieKernel G K)`). A cocharacter
`χ : 𝔾_m ⟶ G` over `K` is a *normalized cocharacter of `(H, X)`*,
`IsNormalizedSl2Cocharacter H X χ`, when all four of the following hold:

1. `Lie.cocharacterLieVector χ = H`. This is the differential `dχ(1) = H`.
2. `X ∈ weightSpace χ (Gm.powerHom _ 2)`: `X` has `χ`-weight `2`, i.e.
   `Ad(χ(t)) X = t² X`.
3. For every integer `w` with `ringChar K ≤ |w|`, the `χ`-weight space
   `weightSpace χ (Gm.powerHom _ w)` of `Lie(G)` is `⊥`.
4. For every character `c : G ⟶ 𝔾_m` of `G`, the composite `χ ≫ c` is the trivial
   character `CommGroupScheme.groupHom (Gm.powerHom _ 0)` of `𝔾_m`, i.e. `t ↦ t⁰`.

Conditions 1–3 are the three conclusions of
`Langlands.Endoscopy.Weighted.GradedNilpotent.GradedSl2IntegrationStatement`, there for a
cocharacter of the connected fixed group composed into `G`. Condition 4 is the
normalization that makes the cocharacter unique. Without it, in `GL_n` in characteristic
`p` the cocharacter `t ↦ χ(t) · (t^p 1_n)` satisfies 1–3 whenever `χ` does: the central
factor has differential `0` and acts trivially on `Lie(G)`.

## `GeometricSl2CocharacterExistenceStatement`

For every algebraically closed field `K` (in the universe `u`), every connected reductive
`G` over `Spec K` with affine structure morphism, every `N : ℕ` with
`WaldspurgerGood N (ringChar K)` and `splitRank G ≤ N`, and all `H, X, Y ∈ Lie(G)` such that

- some cocharacter `ν : 𝔾_m ⟶ G` over `K` has
  `X ∈ Geometry.Building.cocharacterPositiveLie ν` (so `X` is nilpotent), and
- `IsSl2Triple H X Y` (Mathlib: `H ≠ 0`, `⁅X, Y⁆ = H`, `⁅H, X⁆ = 2 • X`,
  `⁅H, Y⁆ = -(2 • Y)`),

there is a cocharacter `χ : 𝔾_m ⟶ G` over `K` with `IsNormalizedSl2Cocharacter H X χ`.

Since `K` is algebraically closed, `splitRank G` is the absolute rank of `G`. The hypotheses
are those of `GradedSl2IntegrationStatement` read over `K`, without the `μ_m`-action. All
grades are then the whole Lie algebra, and the fixed group is the whole group.

## `GeometricSl2CocharacterUniquenessStatement`

Under the same hypotheses on `K`, `G`, `N`, `H`, `X`, `Y`, any two cocharacters
`χ, χ' : 𝔾_m ⟶ G` over `K` with `IsNormalizedSl2Cocharacter H X χ` and
`IsNormalizedSl2Cocharacter H X χ'` are equal.

## Sources and derivation

The statements are derived. Their sources follow, with the way each statement follows from
them.

- Waldspurger, *Endoscopie et changement de caractéristique*, proof of Lemme 2.10.2
  (preprint, p. 28). An `sl₂`-triple `(X, H, Y)` satisfying the conditions of Lemme 2.9.1
  "se relève en un homomorphisme de SL₂ dans G_d". The image of the diagonal torus of
  `SL₂` is a split torus whose Lie algebra is spanned by `H`. The cocharacter
  `t ↦ φ(diag(t, t⁻¹))` of such a homomorphism `φ` has differential `H` and weight `2` on
  `X`. Its image lies in the image of the perfect group `SL₂`, which every character of `G`
  kills: this is condition 4.
- McNinch, *Nilpotent orbits over ground fields of good characteristic*,
  arXiv:math/0209151v2, §3.6, Proposition 18 (p. 11). In good characteristic every
  nilpotent `X` has an *associated* cocharacter: `Ad(φ(t))X = t² X`, with `φ` taking values
  in the derived group of a Levi subgroup in whose Lie algebra `X` is distinguished. Any two
  associated cocharacters are conjugate under `C_G(X)°`. Values in a derived group again
  give condition 4. An associated cocharacter that is dominant for a base pairs with the
  simple roots in `{0, 1, 2}` (the labels of the weighted Dynkin diagram), so its weights on
  `Lie(G)` have absolute value at most `2M`, where `M` is the largest height of a root.
  The inequality `3M < p`, which is part of `WaldspurgerGood`, then gives condition 3.
- McNinch, Lemma 25 (p. 13) and Theorem 26 (p. 14). In a maximal torus of the normalizer of
  the line `K X` there is a unique associated cocharacter, and Galois descent of this
  unique cocharacter gives a rational one over a perfect ground field. The uniqueness
  statement is the analogue in which `H` is fixed in place of the torus. Write `L` for the
  centralizer `C_G(χ(𝔾_m))`. Condition 3 together with `dχ(1) = H` makes `C_G(H)°` equal
  to `L`: a root `β` has `dβ(H) = 0` exactly when `⟨β, χ⟩ ≡ 0 (mod p)`, which with
  `|⟨β, χ⟩| < p` forces `⟨β, χ⟩ = 0`. So `χ'`, which fixes `H = dχ'(1)`, lies in `L`, and
  `χ`, `χ'` lie in a common maximal torus. Choose a base making `χ` dominant. Its labels
  `⟨α, χ⟩` lie in `{0, 1, 2}`, and `|⟨β, χ'⟩| ≤ 2M`, so `⟨α, χ' − χ⟩` is a multiple of `p`
  of absolute value at most `2M + 2 < p`. Hence `χ' − χ` is central, and condition 4 makes
  it trivial.

The hypotheses on `N` and `p` are Waldspurger's condition `(P_N)`, formalized as
`Langlands.Endoscopy.Weighted.WaldspurgerGood`: `p` is prime, `N + 2 ≤ p`, and for every
reduced root datum of rank at most `N` and every base, `3 (coxeterBound − 1) < p`. Here
`coxeterBound − 1` is the largest height of a root.
