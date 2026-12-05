# The Satake transform attached to an Iwasawa decomposition

Module `Langlands.Shimura.Satake.IwasawaSatake`, namespace `Langlands.Shimura.SatakeAlgebra`.
This file constructs the Satake transform in a purely group-theoretic setting and proves that it
is an algebra homomorphism on the Hecke algebra `LevelHeckeAlgebra Ω K` of the module
`Langlands.Shimura.LevelHeckeAlgebra`. It also proves the eigenfunction identity that turns a
character of the group algebra `Ω[Λ]` into a Hecke eigenfunction.

## Source

Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979), §4.2,
formula (19) and Theorem 4.1 (printed pp. 146–147), source
`cartier-1979-representations-padic-groups`, defines the normalized complex transform of a
`K`-biinvariant function `f` by `m ↦ δ(m)^{1/2} ∫_N f(m n) dn`. It descends to
`Λ = M/(M ∩ K)`, where `M` is the Levi factor of the minimal parabolic and `N` its
unipotent radical. With `N ∩ K` of volume `1`, the integral is the sum of `f(m n)` over
the left cosets in `N/(N ∩ K)`.

The module defines the unnormalized transform `S a = ∑_{q ∈ G/K} a(q) [ν q]` over a
commutative ring `Ω`. In Cartier's setting the cosets of valuation represented by `m`
are the `m n K` occurring in that integral. Over `ℂ`, multiplication of each monomial
`[λ]` by `δ(λ)^{1/2}` is an algebra automorphism that gives the normalized transform.
Over another coefficient ring the same construction requires a unit-valued character
of `Λ` representing the half-modulus. Theorem 4.1 identifies the image of the normalized
complex transform with the Weyl invariants.

The module proves multiplicativity by a direct computation with the convolution formula of
`LevelHeckeAlgebra`.

## Setting

- `G` is a group, `K` and `B` are subgroups, `Λ` is an additive commutative group and `Ω` a
  commutative ring.
- `heckeFun a : G ⧸ K →₀ Ω` is the function on left cosets underlying an element `a` of the
  Hecke algebra `LevelHeckeAlgebra Ω K` (the `K`-invariant finitely supported functions on
  `G ⧸ K`).
- `IwasawaValuation K B Λ` is a structure with a map `ν : G → Λ` and the properties
  - `map_mul_mem`: `ν (g k) = ν g` for `k ∈ K`;
  - `map_mem_mul`: `ν (b g) = ν b + ν g` for `b ∈ B`;
  - `exists_mul_eq`: every `g` is a product `b k` with `b ∈ B`, `k ∈ K` (the Iwasawa
    decomposition `G = B K`).

  For the chart valuation `ν` in `Langlands.Shimura.Satake.ChartValuation`, `ν (t u k)`
  is the cocharacter recording the valuations of the torus component `t`.

## Declarations

- `IwasawaValuation.map_one`: `ν 1 = 0`.
- `IwasawaValuation.coset`: the induced map `G ⧸ K → Λ`, with `coset_mk`, `coset_out`,
  `coset_smul` (`ν (b q) = ν b + ν q` for `b ∈ B`) and `coset_mul_out`.
- `IwasawaValuation.transform`: the linear map `(G ⧸ K →₀ Ω) → Ω[Λ]`,
  `a ↦ ∑_q a(q) [ν q]`, with `transform_single`.
- `IwasawaValuation.transform_translate` and `transform_permRep`: for a `K`-invariant `b` and
  any `g ∈ G`, `∑_q b(q) [ν (g q)] = [ν g] · S b`. Proof: write `g = β k`; then
  `ν (β k q) = ν β + ν (k q)`, and the sum over `q` of `b(q) [ν (k q)]` equals `S b` because `b`
  is invariant under `k`.
- `IwasawaValuation.satake`: the Satake transform as an `Ω`-algebra homomorphism
  `LevelHeckeAlgebra Ω K →ₐ[Ω] AddMonoidAlgebra Ω Λ`, with `satake_apply`. The unit goes to `[0]`
  by `map_one`. For multiplicativity, the convolution formula `heckeAct_apply` writes `a * b` as
  `∑_q a(q) · q.out · b`, and `transform_permRep` turns each term into `a(q) [ν q] · S b`.
- `IwasawaValuation.satake_coeff`: the coefficient of `S a` at `λ` is the sum of the values of
  `a` on the cosets `q` with `ν q = λ`.
- `IwasawaValuation.sum_eval_mul_out`: for an `Ω`-algebra homomorphism
  `χ : Ω[Λ] → Ω` and `φ(x) = χ([ν x])`,
  `∑_q a(q) φ(x · q.out) = χ(S a) φ(x)` for all `x ∈ G` and all `a` in the Hecke algebra. This is
  the statement that `φ`, viewed as a vector of the induced representation, is an eigenvector of
  the Hecke operator of `a` with eigenvalue `χ(S a)`. It follows from `transform_translate` by
  applying `χ`.
