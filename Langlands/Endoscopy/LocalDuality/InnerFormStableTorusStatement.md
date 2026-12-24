# A maximal torus of the inner form, on `K`-points

`Langlands.Endoscopy.LocalDuality.InnerFormStableTorusStatement : Prop`
states, on `K`-points of `G`, that the inner form of `G` defined by `c` has a
maximal torus defined over `F`, and that this torus satisfies Hilbert's
Theorem 90 over a splitting field. It is a derived statement: it is the input
of J.-P. Serre, *Galois cohomology*, Springer 1997, III §4.3 (proof of
Lemma 6, which cites Rosenlicht's theorem and A. Borel, *Linear algebraic
groups*, 2nd ed., Theorem 18.2 (i), printed p. 218; and step (ii) of the proof
of Theorem 4 for Hilbert 90), written for the twisted Galois action on `G(K)`.

## Setting

As in `Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerStatement`:

* `F` is a field of characteristic `0`, `K` a separable closure of `F`, and
  `Γ = Gal(K/F) = K ≃ₐ[F] K` with the Krull topology;
* `G` is an affine group scheme locally of finite type over `Spec F`, and
  `z : Z ⟶ G` is central (`IsCentral z`); `G(K)` is
  `G.affinePoints (CommAlgCat.of F K)` with the Galois action `σ • g`;
* `c : Γ → G(K)` is locally constant and its defect `c(στ)⁻¹ (c(σ) σ(c(τ)))`
  is the image of a `K`-point of `Z`; write `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`.

## Conclusion

There are a commutative group scheme `S` over `Spec K`, a homomorphism
`j : S → G_K` to the base change `GaloisPointComparison.baseChanged F K G` with
`IsMaximalTorus j`, and a subgroup `T` of `G(K)` such that

1. `T` is the image of `S(K)` in `G(K)`: `x ∈ T` if and only if `x` is
   `GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map j s)`
   for some `s : rationalPoints S.toGrp`;
2. `T` is stable under `⋆`: `c(σ) σ(x) c(σ)⁻¹ ∈ T` for all `σ` and `x ∈ T`;
3. (Hilbert 90) there is an open subgroup `Δ₀ ≤ Γ` such that for every open
   subgroup `Δ ≤ Δ₀` and every locally constant `a : Γ → G(K)` with values in
   `T` and `a(δε) = a(δ) (δ ⋆ a(ε))` for `δ, ε ∈ Δ`, there is `t ∈ T` with
   `a(δ) = t⁻¹ (δ ⋆ t)` for all `δ ∈ Δ`.

## Mathematical origin

By Cartier's theorem `G` is smooth. Since the defect of `c` is central,
`σ ↦ Int(c(σ))` is a continuous `1`-cocycle of `Γ` with values in the inner
automorphisms of `G_K`, and Galois descent gives an `F`-form `G'` of `G` with
`G'(K) = G(K)` and Galois action `⋆`. The identity component of `G'` has a
maximal torus `T'` defined over `F` (Rosenlicht; Borel, Theorem 18.2 (i)).
Its base change is a maximal torus of `G'_K = G_K`, which gives `S`, `j` and
`T = T'(K)`; `T` is `⋆`-stable because `T'` is defined over `F`. The torus `T'`
splits over a finite Galois extension `L` of `F`; for `Δ₀ = Gal(K/L)` and an
open `Δ ≤ Δ₀`, the action `⋆` of `Δ` on `T ≅ (Kˣ)^r` is coordinatewise, and
Hilbert's Theorem 90 for `K` over the fixed field of `Δ` gives item 3.

The module states the proposition and does not prove it.
