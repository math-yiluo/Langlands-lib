# Positivity of the negative heights on one side of the centralizer descent

Module `Langlands.Endoscopy.Weighted.CentralizerSide`.

This module proves, for one side of the centralizer descent of Waldspurger (2009, §4.3), the
key step of Arthur's positivity lemma (Arthur, *The characters of discrete series as orbital
integrals*, Invent. Math. 32 (1976), Lemma 3.6): for chambers `S`, `S'` adjacent along `v` and
a point `n` of the unipotent group `N(S')`, the negative height `-H_S(n)` is a nonnegative
multiple of `v`. The theorem `TwistedHeightData.exists_neg_height_eq_smul` is stated for height
data on a group `G` whose automorphism `θ` of the Levi factor comes from an automorphism `δ` of
`G`; it applies to `G̃` (with the twisting automorphism) and to the connected centralizer
(with `δ` the identity).

## Finite sums

- `finsum_cond_eq_sum`: a conditional finite sum `∑ᶠ (x) (_ : P x), g x`, with `g` vanishing off
  a finset `s`, is the sum of `g` over `s.filter P`.
- `sum_image_fibre_mul`: regrouping `∑_{β ∈ g(s), Q β} (∑_{α ∈ s, g α = β} c α) · h β` as
  `∑_{α ∈ s, Q (g α)} c α · h (g α)`.

## Vectors of characters

Let `Rr : RootRealization i R` be a root realization of a split torus `i : A₀ → G`: the space
`ℝ ⊗ X_*(A₀)` is identified (`Rr.equiv`) with the subspace `Rr.space` of the Euclidean space `E`,
and `Rr.vector ν` is the vector of a cocharacter `ν`.

- `RootRealization.characterFunctional χ`: the linear form on `Rr.space` that sends the vector
  of `ν` to the integer pairing `⟨χ, ν⟩` of a character `χ` of `A₀` (`characterFunctional_equiv`).
- `RootRealization.charVector χ`: its representing vector in `Rr.space` (by the Riesz
  representation on the finite-dimensional space `Rr.space`), so that
  `⟪charVector χ, Rr.vector ν⟫ = ⟨χ, ν⟩` (`inner_charVector`, `charVector_mem`). It is the only
  vector of `Rr.space` with this property (`eq_charVector`), and `χ ↦ charVector χ` is additive
  (`charVectorHom`).

## Direction and sign from the weight pairings

`RootRealization.exists_neg_eq_smul_of_weightPairings`. Let `G` be smooth and locally of finite
type, `f : A → A₀` a homomorphism of tori, `𝔞 = Rr.subtorusSpace f`, and `S`, `S'` chambers of
`𝔞` adjacent along `v`. For a character `α` of `A₀` write `m_α` for the dimension of the weight
space of `α` in the Lie algebra of `G`. Let `H ∈ 𝔞` and assume:

1. (`hkill`) for every cocharacter `q` of `A` with `⟪v, x_q⟫ = 0`, where `x_q` is the vector of
   `q ≫ f`, such that every root of `R` whose restriction to `𝔞` is not a multiple of `v` has
   the sign on `x_q` prescribed by `S` (weakly), and for every character `β` of `G_m`: every
   `d ∈ E` with `⟪d, Rr.vector ν⟫ = ⟨∑_{(q ≫ f) ≫ α = β} m_α α, ν⟩` for all `ν` satisfies
   `⟪d, H⟫ = 0`;
2. (`hrefl`) for `q` with `⟪v, x_q⟫ = 0`, every character `β` of `G_m` and every `d ∈ Rr.space`
   as in 1, `⟪d, v⟫ = 0`;
3. (`hsign`) for every regular cocharacter `τ` of `A` whose positive roots are `S`, every `d`
   with `⟪d, Rr.vector ν⟫ = ⟨∑_{⟨α, τ ≫ f⟩ > 0} m_α α, ν⟩` for all `ν` satisfies `⟪d, H⟫ ≤ 0`;
4. (`hcentral`) `H` is orthogonal to every vector of `𝔞` orthogonal to all roots of `R`.

Then `-H = r v` for some `r ≥ 0`.

Proof. The weights `α` with nonzero weight space form a finite set `W_c`
(`finite_weightSpace_ne_bot`), and their multiplicities are positive because the Lie algebra of
a smooth group of finite type is finite-dimensional. Put `W = {charVector α : α ∈ W_c}` with
weight `m_β = ∑_{charVector α = β} m_α`. Every root of `R` lying in `Rr.space` is the vector of a
relative root, which is a weight (`RootRealization.roots`, `eq_charVector`); the other roots lie
in the orthogonal complement of `Rr.space`, hence are orthogonal to `𝔞`. Conversely a member of `W` is
`charVector 0 = 0`, or the vector of a nonzero weight, which is a relative root and so has a
root of `R` as its vector. The sums over the level sets of `x_q` and over the
positive side of `x_τ` in `RootRealization.exists_neg_eq_smul_of_rootWeights`
(`Langlands.Endoscopy.Weighted.CentralizerDirection`) are inner products with
`charVector (∑ m_α α)` over the corresponding sets of weights (`sum_image_fibre_mul`,
`finsum_cond_eq_sum`), so hypotheses 1–4 give its hypotheses, and it gives the conclusion.

## The per-side theorem

`TwistedHeightData.exists_neg_height_eq_smul`. Let `F` be a nonarchimedean local field, `G`
connected reductive with a root realization `Rr` of a split torus satisfying
`RealizesReflections`, `V : LeviTorus Rr m δ.hom θV` a Levi torus of the Levi factor
`m : M → G` with `𝔞 = Rr.subtorusSpace V.f` a Levi space of `R`, and
`D : TwistedHeightData B U M R 𝔞` height data such that:

- `m ≫ δ = δM ≫ m` and `D.θ` is the map induced by `δM` on rational points;
- `D.embedM` is the map induced by `m`, the pairing `D.pair` is realized through `V.fM`
  (`RealizesPairing`), and the unipotent groups `D.N` are the dynamic unipotent groups of the
  regular cocharacters (`RealizesUnipotent`);
- `U.K` is in adjoint integral position with respect to every cocharacter of `V.torus`;
- the heights of points of `N(S')` are orthogonal to the central directions of `𝔞`.

Then for chambers `S`, `S'` of `𝔞` adjacent along `v` and `n ∈ D.N S'` there is `r ≥ 0` with
`-H_S(n) = r v`.

Proof. Apply `exists_neg_eq_smul_of_weightPairings` with `H = H_S(n)`. Hypothesis 1 is
`TwistedHeightData.inner_height_eq_zero_of_wall`
(`Langlands.Endoscopy.Weighted.CentralizerSideWall`), hypothesis 2 is
`RootRealization.inner_eq_zero_of_wall` (`Langlands.Endoscopy.Weighted.CentralizerSideFibre`),
hypothesis 3 is `TwistedHeightData.inner_height_nonpos_of_regular`
(`Langlands.Endoscopy.Weighted.CentralizerSideSign`), and hypothesis 4 is the last assumption.
