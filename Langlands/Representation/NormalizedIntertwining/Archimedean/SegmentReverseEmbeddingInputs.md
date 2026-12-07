# Hermitian duality inputs for the reverse segment embedding

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReverseEmbeddingInputs`,
namespace `Langlands.NormalizedIntertwining.Archimedean`. It contains six `Prop`-valued
definitions and no proofs. The source is Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), 605–674 (`moeglin-waldspurger-1989-residual-spectrum`, PDF page =
printed page − 603): §I.9, proof of the Proposition, step (4) (printed p. 638), for `F = ℝ` and
`F = ℂ`. Also used are §I.1 (4) (printed p. 607) and §I.5, with property (1) (printed p. 612).

The setting is that of the modules
`Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs` and
`…Archimedean.SegmentHeadProductReduction` and their pages. These cover blocks and their
`(𝔤, K)`-modules (`Block.KFinite`, `Block.gkRep`, `Block.gkLie`). They also cover the
`(𝔤, K)`-modules `I(π, s)` of normalized block inductions, maps between them (`InducedMap`),
discrete series blocks (irreducible admissible with `IsDiscreteSeriesBlock S δ t` for some `t`,
MW §I.3), and blocks `J` with `IsSegmentQuotient J δ k hd h a`, which realize MW's
`J(δ, a, a + k)`. Write `π[x]` for the twist by `|det|_F^x` and `×` for normalized parabolic
induction. Each `…For` is stated for one field, or for one archimedean parameter system `S`. The
matching `…Statement` is the conjunction of the case `F = ℝ` (with `realParameterSystem`) and the
case `F = ℂ` (with `complexParameterSystem`).

## Step (4) of MW's proof

MW's proof of Proposition I.9 deduces from Lemma I.8 that `J = J_1 × ⋯ × J_m` is a quotient
of `I = δ_(1)[v_1] × ⋯ × δ_(r)[v_r]`, `v_1 ≥ ⋯ ≥ v_r`. For step (4) they write: "Appliquons ce
résultat aux triplets `(δ̃_i, −b_i, −a_i)` qui vérifient les mêmes hypothèses et dualisons le
résultat obtenu". The result is that the Langlands quotient of `I` is a submodule of `J`. The
Library states the dualized surjection as `DiscreteSeriesSegmentReverseEmbeddingStatement`
(module `…Archimedean.SegmentHeadProductReduction`). This module splits the dualization into two
statements in Hermitian form, and the reduction below composes them with Lemma I.8.

The Hermitian form replaces contragredients by Hermitian duals, that is, complex conjugates of
contragredients. Discrete series blocks are unitary. Their Langlands parameter is a single
discrete block: for `realParameterSystem` a block with `IsRealUnitaryDiscreteBlock` (real
exponent `0`), and for `complexParameterSystem` a unitary character of `ℂ^×` (exponent of real
part `0`). A unitary `δ` is its own Hermitian dual, and the Hermitian dual of `δ[x]` for real
`x` is `δ[−x]`. So the Hermitian
form of MW's triple `(δ̃_i, −b_i, −a_i)` is `(δ_i, −b_i, −a_i)`, with the same discrete series.
The induced parameter `s` becomes `−s̄`, as in the Hermitian form of the adjoint formula
§I.1 (4) stated by `AdjointFor` (module `…Archimedean.Adjoint`). There the reverse operator acts
on `I(σπ, −σs̄)`.

## `HasBlockHermitianPairing`

For blocks `δ`, `δ'` of the same group `GL_d(F)`, `HasBlockHermitianPairing δ δ'` says that
there is a map `H : δ_K × δ'_K → ℂ` on the `K`-finite functions with these properties:

- `H` is conjugate-linear in the first variable and linear in the second
  (`δ.KFinite →ₗ⋆[ℂ] δ'.KFinite →ₗ[ℂ] ℂ`);
- its left and right kernels are zero: if `H(v, w) = 0` for all `w` then `v = 0`, and if
  `H(v, w) = 0` for all `v` then `w = 0`;
- `H(k·v, k·w) = H(v, w)` for `k ∈ K = O(d)` or `U(d)` (`gkRep`);
- `H(X·v, w) + H(v, X·w) = 0` for every `X` in the real Lie algebra `𝔤𝔩_d(F)`, acting through
  `gkLie (1 ⊗ₜ X)`. For `F = ℂ` this is the real Lie algebra of `GL_d(ℂ)`.

The identity is imposed only for real `X`, the convention of the invariant forms in `AdjointFor`.
For a complex combination `Z = z ⊗ X` it gives `H(Z·v, w) + H(v, Z̄·w) = 0` with `Z̄ = z̄ ⊗ X`.

For admissible `δ` and `δ'`, `K`-invariance makes `H` vanish between isotypic components of
different `K`-types. The components are finite-dimensional, so the two kernel conditions make
`H` a perfect pairing of the `γ`-isotypic components of `δ` and `δ'` for every `K`-type `γ`.
Then `w ↦ H(·, w)` identifies the `(𝔤, K)`-module of `δ'` with the `K`-finite Hermitian dual of
that of `δ`.

## `SegmentQuotientHermitianDualFor` and `SegmentQuotientHermitianDualStatement`

Let `δ` be an irreducible admissible block of `GL_d(F)`, `d > 0`, with
`IsDiscreteSeriesBlock S δ t` for some `t`. Let `k, n ∈ ℕ` with `(k + 1) d = n`, let `a ∈ ℝ`,
and let `J`, `J'` be blocks of `GL_n(F)` with

- `IsSegmentQuotient J δ k hd h a`, so `J` realizes `J(δ, a, a + k)`, the irreducible quotient
  of `δ[a + k] × ⋯ × δ[a]`;
- `IsSegmentQuotient J' δ k hd h (−a − k)`, so `J'` realizes `J(δ, −a − k, −a)`, the
  irreducible quotient of `δ[−a] × ⋯ × δ[−a − k]`.

Then `HasBlockHermitianPairing J J'`.

The rank `n` and the proof `h : (k + 1) d = n` are arguments, as in `IsSegmentQuotient`. Take
`k = 0` and `a = 0`. By `isSegmentQuotient_self_zero` (module `…Archimedean.SegmentQuotientSelf`),
an irreducible admissible `δ` satisfies `IsSegmentQuotient δ δ 0 hd h 0` with
`h : (0 + 1) d = d`. With `J = J' = δ`, the statement then gives `HasBlockHermitianPairing δ δ`
for every discrete series block `δ`.

### Provenance

This is derived from MW §I.5 and from the uniqueness of Langlands quotients. It is the
Hermitian form of the fact that the contragredient of `J(δ, a, b)` is `J(δ̃, −b, −a)`, which
MW use in step (4).

All representations in this argument are representations of `GL_n(F)`, `n = (k + 1) d`, the
group to which the `k + 1` copies of `δ` are induced. Put `μ = a + k/2`, and write `[x]` for the
twist by `|det|_F^x` on `GL_n(F)`. By §I.5 (1), `U = J(δ, a, a + k)[−μ]` is unitary. Twisting
by `|det|_F^{−μ}` carries `δ[a + k] × ⋯ × δ[a]` to `δ[k/2] × ⋯ × δ[−k/2]`. Twisting by
`|det|_F^{μ}` carries `δ[−a] × ⋯ × δ[−a − k]` to the same induced representation. This is a
standard module, so it has a unique irreducible quotient. Hence `J ≅ U[μ]` and `J' ≅ U[−μ]` as
`(𝔤, K)`-modules of `GL_n(F)`. A positive definite invariant form on `U` is an invariant
Hermitian pairing between `U[μ]` and `U[−μ]`. Indeed the compact group `K = O(n)` or `U(n)` of
`GL_n(F)` acts in the same way on both, since `|det|_F = 1` on `K`. Differentiating the
characters `|det|_F^{μ}` and `|det|_F^{−μ}` of `GL_n(F)` along a real `X ∈ 𝔤𝔩_n(F)` gives
opposite real scalars `c(X)` and `−c(X)`. These are added to the action of `X` on `U[μ]` and on
`U[−μ]`, and they cancel in `H(X·v, w) + H(v, X·w)` because `μ` is real. Transporting the pairing
along the two isomorphisms gives the statement.

## `InducedHermitianTransposeFor` and `InducedHermitianTransposeStatement`

Let `B` and `C` be block shapes of the same `N`, and let `π, π'` be families of blocks for `B`
and `τ, τ'` families for `C`. Assume that all of `π_j`, `π'_j`, `τ_j`, `τ'_j` are irreducible
and admissible, and that `HasBlockHermitianPairing (π j) (π' j)` and
`HasBlockHermitianPairing (τ j) (τ' j)` hold for every `j`. Let `s ∈ ℂ^B` and `t ∈ ℂ^C`. If
some `InducedMap` from `I(π', −s̄)` to `I(τ', −t̄)` is surjective, then some `InducedMap` from
`I(τ, t)` to `I(π, s)` is injective. Here `−s̄` is `fun j => −star (s j)`.

The shapes `B` and `C` are arbitrary, so the source and target inductions may come from
different Levi subgroups of `GL_N(F)`.

### Provenance

This is derived. It is the Hermitian form of MW's "dualisons", that is, of passing to
contragredients of admissible `(𝔤, K)`-modules.

For admissible blocks with entrywise pairings `H_j`, integrate over `K = O(N)` or `U(N)` the
product pairing `⊗_j H_j` of the values of `f ∈ I(π, s)` and `f' ∈ I(π', −s̄)`. These values are
vectors of the blocks of the Levi subgroup `GL_{N_1}(F) × ⋯ × GL_{N_m}(F)` of `B`, each paired by
`H_j` at its own rank `N_j`. This defines a pairing of the `K`-finite functions that is invariant
under `K` and skew under every real `X ∈ 𝔤𝔩_N(F)`. It is the pairing behind the Hermitian
adjoint formula §I.1 (4). Indeed, on the Levi the
conjugate of `∏_j |det m_j|_F^{s_j}` times `∏_j |det m_j|_F^{−s̄_j}` is `1`. The remaining
modulus factor `δ_P` is absorbed by the integration over `P \ GL_N(F)`. By Frobenius
reciprocity for `K`, the pairing is nondegenerate on `K`-finite vectors. Inductions of admissible blocks are
admissible, so every `K`-finite linear functional on `I(π', −s̄)_K` has the form
`f' ↦ P(f, f')` for a unique `f ∈ I(π, s)_K`.

Now let `p : I(π', −s̄) → I(τ', −t̄)` be onto, and let `Q` be the pairing of `I(τ, t)` with
`I(τ', −t̄)`. Define `ι(g)` by `P(ι(g), f') = Q(g, p(f'))`. Then `ι` is a map of
`(𝔤, K)`-modules. It is injective because `p` is onto and `Q` has zero left kernel. Irreducibility
of the blocks is part of the hypotheses but is not used in this derivation.

## `DiscreteSeriesSegmentReverseEmbeddingReductionStatement`

`DiscreteSeriesSegmentDiagramStatement → SegmentQuotientExistenceStatement →
SegmentQuotientHermitianDualStatement → InducedHermitianTransposeStatement →
DiscreteSeriesSegmentReverseEmbeddingStatement`.

The first two hypotheses are MW Lemma I.8 (ii) for discrete series and the existence of blocks
realizing `J(δ, a, a + k)` for discrete series `δ` (module `…Archimedean.GenericSegmentInputs`).
The conclusion is the dual form of Lemma I.8 (module `…Archimedean.SegmentHeadProductReduction`).
This file states the implication and does not prove it.

### Provenance

This is derived from step (4) of MW's proof of Proposition I.9 in the Hermitian form described
above. Use the notation of `DiscreteSeriesSegmentReverseEmbeddingFor`: discrete series blocks
`π_i`, positions `x_i`, blocks `J_i` realizing `J(π_i, x_i, x_i + k_i)`, centres
`μ_i = x_i + k_i/2` with `μ_i − μ_j < 1` for `i < j`, and `λ = segmentParameter k μ`. Let `w'` be
a permutation with `λ' = w'^{-1} λ` decreasing and `π' = w'^{-1}(segmentBlocks k π)`, and let
`r₀ = Fin.revPerm`. The derivation has six steps.

1. **Reflected data.** Put `x̃_i = −x_i − k_i`. `SegmentQuotientExistenceStatement` gives blocks
   `J̃_i` realizing `J(π_i, x̃_i, x̃_i + k_i) = J(π_i, −x_i − k_i, −x_i)`. The reflected centres
   are `μ̃_i = −μ_i`.
2. **Reflected exponents.** The parameter `λ̃ = segmentParameter k μ̃` satisfies
   `λ̃_j = −λ_{w(j)}` for the reversal `w = segmentReversal k` within each segment. Put
   `w'' = w w' r₀`. Then `w''^{-1} λ̃ = −r₀ λ'`, and the blocks `w''^{-1}(segmentBlocks k π)` are
   those of `r₀ π'`, because `w` preserves each segment.
3. **Lemma I.8 for the reflected data.** Apply `DiscreteSeriesSegmentDiagramFor` to `π`, `x̃`,
   `J̃`, `σ = 1`, `w''` and `s = 0`. Condition (a) holds because `−r₀ λ'` is decreasing, and
   condition (b) holds for `σ = 1`. Condition (c) reads `−1 < μ̃_i − μ̃_j = μ_j − μ_i`, which is
   the hypothesis `μ_i − μ_j < 1`. By conclusion (ii), `A₃` is holomorphic at `0` and its value
   maps onto `E(0)(I(J̃, 0))`, with `E(0)` injective. This gives a surjective map of
   `(𝔤, K)`-modules `I(r₀ π', −r₀ λ') → I(J̃, 0)`.
4. **Pairings of the blocks.** The blocks of `r₀ π'` are discrete series, and
   `SegmentQuotientHermitianDualStatement` with `k = 0` and `a = 0` pairs each with itself. The
   same statement with `a = x_i` pairs `J_i` with `J̃_i`.
5. **Parameters.** `r₀ λ'` is real, so `−r₀ λ'` is `−conj(r₀ λ')`, and `0 = −conj 0`.
6. **Transposition.** `InducedHermitianTransposeStatement`, with `π = π' = r₀ π'`,
   `s = r₀ λ'`, `τ = J`, `τ' = J̃` and `t = 0`, gives an injective map
   `I(J, 0) → I(r₀ π', r₀ λ')`. This is the conclusion of
   `DiscreteSeriesSegmentReverseEmbeddingFor`.

In step 2 the reflected family lives on `permutedShape (segmentShape n k) w''^{-1}`, while `r₀ π'`
lives on `permutedShape (permutedShape (segmentShape n k) w'^{-1}) r₀`. These two block shapes
have equal sizes, because `w` preserves segments, but they are not the same expression.
