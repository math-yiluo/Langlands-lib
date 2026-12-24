# A maximal torus of a twisted form, on `K`-points of `G`

`Langlands.Endoscopy.LocalDuality.TwistedFormStableTorusStatement : Prop`
states that if an `F`-group `H` becomes isomorphic to `G` over `K`, by an
isomorphism carrying the Galois action on `H(K)` to the action on `G(K)` twisted
by `c`, then the conclusion of
`Langlands.Endoscopy.LocalDuality.InnerFormStableTorusStatement` holds for `c`:
some maximal torus of `G_K` has a group of `K`-points that is stable under the
twisted action and satisfies Hilbert's Theorem 90 for it over small open
subgroups of `Gal(K/F)`. It is the step of J.-P. Serre, *Galois cohomology*,
Springer 1997, III §4.3 (proof of Lemma 6, and step (ii) of the proof of
Theorem 4, printed pp. 144–145) that takes a maximal `F`-torus of the twisted
group and reads it on `K`-points of `G`.

## Setting

* `F` is a field of characteristic `0`, `K` a separable closure of `F`, and
  `Γ = Gal(K/F) = K ≃ₐ[F] K` with the Krull topology;
* `G` and `H` are group schemes over `Spec F` with affine structure morphisms,
  locally of finite type;
* `e : GaloisPointComparison.baseChanged F K H ≅ GaloisPointComparison.baseChanged F K G`
  is an isomorphism of group schemes over `K`, and
  `Φ : H(K) → G(K)` is its map on `K`-points,
  `baseChangeCoeffEquiv F K G ∘ rationalPoints.map e.hom ∘ (baseChangeCoeffEquiv F K H)⁻¹`;
* `c : Γ → G(K)` is any map with `Φ(σ • h) = c(σ) σ(Φ(h)) c(σ)⁻¹` for all
  `σ` and `h`. Write `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`.

## Conclusion

There are a commutative group scheme `S` over `Spec K`, a homomorphism
`j : S → G_K` with `IsMaximalTorus j`, and a subgroup `T` of `G(K)` such that

1. `x ∈ T` if and only if `x` is
   `GaloisPointComparison.baseChangeCoeffEquiv F K G (rationalPoints.map j s)`
   for some `s : rationalPoints S.toGrp`;
2. `c(σ) σ(x) c(σ)⁻¹ ∈ T` for all `σ` and `x ∈ T`;
3. there is an open subgroup `Δ₀ ≤ Γ` such that for every open subgroup
   `Δ ≤ Δ₀` and every locally constant `a : Γ → G(K)` with values in `T` and
   `a(δε) = a(δ) (δ ⋆ a(ε))` for `δ, ε ∈ Δ`, there is `t ∈ T` with
   `a(δ) = t⁻¹ (δ ⋆ t)` for all `δ ∈ Δ`.

These are the three clauses of the conclusion of
`InnerFormStableTorusStatement`, word for word.

## Mathematical origin

By Cartier's theorem `H` is smooth, and its identity component has a maximal
torus `T_H` defined over `F` (Rosenlicht; A. Borel, *Linear algebraic
groups*, 2nd ed., Theorem 18.2 (i), printed p. 218). Its base change is a
maximal torus of `H_K`, and composing with `e` gives `j`. The group `T` is
`Φ(T_H(K))`; it is `⋆`-stable because `T_H(K)` is stable under the Galois
action and `Φ` carries that action to `⋆`. Item 3 is Hilbert's Theorem 90 for
the torus `T_H` over a splitting field (Serre, III §4.3, step (ii) of the
proof of Theorem 4), transported by `Φ`.

The module states the proposition and does not prove it.
