# Frobenius reciprocity for a minimal principal series

`MinimalPrincipalSeriesFrobeniusStatement` concerns a linear real reductive
group, a minimal parabolic pair `P` with Langlands decomposition `M A N`, and
minimal principal series data `d = (σ, ν)` (`MinimalPrincipalSeriesData`). Let
`X` be a `(𝔤_ℂ, K)`-module and `S : X → σ` a complex-linear map such that

* `S (Y · x) = 0` for `Y` in the nilradical `𝔫`,
* `S (m · x) = σ(m) (S x)` for `m ∈ M` lying in `K`,
* `S (H · x) = (ν + ρ)(H) S x` for `H ∈ 𝔞`, with `ρ = ParabolicPair.rho`.

Here `x` is any vector of `X`, and `Y` and `H` act through `1 ⊗ Y` and `1 ⊗ H`
in `𝔤_ℂ`. The statement asserts that for every witness `W` of
`d.HarishChandraModule` there is a compact and Lie intertwiner `T` from `X` to
the Harish-Chandra module of the principal series. In the compact picture,
`T x` is the function `k ↦ S (k⁻¹ x)` on `K`: the vector `T x` lies in
`L²(K, σ)`, and `(T x).1.1` denotes that element. The two agree almost
everywhere for the normalized Haar measure.

The signs follow the conventions of `P.normalizedInductionRep`. A function `F`
of the induced picture satisfies `F(g m exp(X) n) = e^{-(ν + ρ)(X)} σ(m)⁻¹ F(g)`,
and `G` acts by left translation, `(g F)(x) = F(g⁻¹ x)`. The evaluation
`F ↦ F(1)` therefore kills `𝔫`, intertwines `M ∩ K` with `σ`, and turns `H ∈ 𝔞`
into multiplication by `(ν + ρ)(H)`. `T` is the inverse of this evaluation, and
`S` is evaluation at `1` composed with `T`.

Source — Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
Lemma 3.8.2, pp. 97–98. For any `(𝔤, K)`-module `V`, `T ↦ T(·)(1)` is a
bijection from the intertwiners `V → H^{σ,ν}_K` onto the `(𝔭, ⁰M)`-maps
`V ⧸ 𝔫V → H_{σ,ν}`. The inverse is `S~(v)(k) = S(k v)`, and
`𝔤 = 𝔨 + 𝔞 + 𝔫` is used to check that `S~` respects the Lie action. Wallach
uses right translations and the decomposition `G = N A K`. The statement above
is the same construction in the left-translation convention of the Library.
This file states the direction `S ↦ T` of the bijection.

The statement is one of the inputs that the algebraic subrepresentation theorem
`AlgebraicMinimalPrincipalSeriesSubrepresentationStatement` (S5.3a of the
[real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md))
is reduced to.
