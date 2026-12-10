# The zero Levi of a Levi of inner type is of inner type

Module `Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType`.

Let `P` be a parabolic pair of a linear real reductive group `R` whose Levi group
`L = P.leviGroup` is of inner type (`hL : P.leviGroup.IsInnerType`; for every Levi this is a
clause of `LanglandsDecompositionStatement`). The group `M = ⁰M_P = P.zeroLevi` and the zero
group `⁰L = L.zeroReductive hL` consist of the same elements of `𝔸ˣ`: the elements of the Levi
on which every continuous real character has square `1`. This module deduces that `M` is of
inner type from the Library theorem `zeroReductive_isInnerType` for `⁰L`. In Knapp's
terminology, `M` is the group `⁰L` of the Levi (Knapp 1986, §V.5); the module checks this
identification for the two constructions of the Library.

## Results (namespace `Langlands.RealReductive.ParabolicPair`)

- `zeroLeviToLeviZero P g`: an element of `M` as an element of the zero group of `L`.
- `zeroLevi_lieAlgebra_eq P hL`: the Lie algebras of `M` and of `⁰L` are the same subspace of
  `𝔸`. Both are defined by `exp(tX)` lying in the group for every real `t`, and the two groups
  have the same elements.
- `complexZeroLeviToLeviZero P hL`: the complexification `𝔪_ℂ → ⁰𝔩_ℂ` of this identification,
  with `complexZeroLeviInclusion_tmul`, `complexZeroLeviInclusion_lie` (a Lie algebra map),
  `complexZeroLeviToLeviZero_injective` and `exists_complexZeroLeviInclusion_eq` (surjective, by
  induction on tensors).
- `complexAdjoint_complexZeroLeviInclusion P hL m X`: for `m ∈ M`, `Ad(m)` on `⁰𝔩_ℂ` restricts
  along the inclusion to `Ad(m)` on `𝔪_ℂ`.
- `zeroLevi_isInnerType P hL : P.zeroLevi.IsInnerType`. Proof: for `m ∈ M`, `Ad(m)` on `⁰𝔩_ℂ`
  is an inner automorphism (`zeroReductive_isInnerType`). Since the inclusion is a bijective
  Lie algebra map, the Library lemma `exists_innerAutomorphism_intertwines` gives an inner
  automorphism of `𝔪_ℂ` that corresponds to it; by the previous item and injectivity of the
  inclusion it is `Ad(m)` on `𝔪_ℂ`.
