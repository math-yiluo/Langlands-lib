# Normalizer conjugation of positive torus points and centralizers of Levi images

Here `G` is a group scheme and `T` a commutative group scheme over a number field `F`, with a
homomorphism `i : T → G`. The statements do not require `T` to be a torus.

- `conj_map_of_isNormalizingPoint`: if a rational point `n` of `G` normalizes `i` through the
  automorphism `σ` of `T` (`IsNormalizingPoint i n σ`, that is, `i ≫ Int(n) = σ ≫ i`), then
  `n i(τ) n⁻¹ = i(σ(τ))` in `G(𝔸)` for every adelic point `τ` of `T`.
- `conj_mem_imageSubgroup_of_isNormalizingPoint`: under the same hypothesis, conjugation by `n`
  maps the subgroup `PositiveRealTorus.imageSubgroup F T G i` of `G(𝔸)` into itself.
- `conj_mem_centralizer_of_isWeylConjugation`: let `(w, c)` be a Weyl conjugation
  (`IsWeylConjugation p l q l' w c`) for homomorphisms `p : P → G`, `l : M → P`, `q : Q → G`,
  `l' : M' → Q`. If `t ∈ G(𝔸)` commutes with the image of every adelic point of `M'` under
  `l' ≫ q`, then `w⁻¹ t w` lies in the centralizer of the image of `M(𝔸)` under `l ≫ p`.

## Proof

The first is the defining identity `i ≫ Int(n) = σ ≫ i` evaluated on the adelic point `τ`, with
`GroupScheme.comp_innerIso_hom` identifying the inner automorphism on points with conjugation.
For the second, an element of the image subgroup is `i(τ)` with `τ` in
`PositiveRealTorus.intrinsicSubgroup`; by the first statement its conjugate is `i(σ(τ))`, and
`σ(τ)` is again in the intrinsic subgroup by `PositiveRealTorus.map_intrinsicSubgroup_le`. For the
third, since `c` is an isomorphism every `m ∈ M(𝔸)` is `c(m')` with `m' = c⁻¹(m)`, and
`IsWeylConjugation.adelic_comp_eq` gives `(l ≫ p)(m) = w⁻¹ (l' ≫ q)(m') w`; the commutation with
`w⁻¹ t w` then follows from the hypothesis on `t` by a computation in the group.
