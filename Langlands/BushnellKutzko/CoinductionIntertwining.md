# Intertwining of coinduced representations of subgroups

Module: `Langlands.BushnellKutzko.CoinductionIntertwining`.

This module collects facts about representations of a subgroup `U` of a group `G` coinduced from a
subgroup `K ≤ U`, in the function model of Mathlib's `Representation.coind`: the space of functions
`f : U → W` with `f (k u) = ρ(k) f(u)`, on which `U` acts by right translation. The intertwining
sets are those of `Langlands.BushnellKutzko.RepresentationIntertwining`: `Intertwines ρ₁ ρ₂ y`
means that there is a nonzero linear map `f` with `f ∘ ρ₁(y h y⁻¹) = ρ₂(h) ∘ f` for all
`h ∈ y⁻¹K₁y ∩ K₂`. These are the facts of Bushnell and Kutzko, *The admissible dual of GL(N) via
compact open subgroups* (1993), (4.1.1)–(4.1.3), printed pp. 144–145, used in the proof of
(5.1.19), printed p. 165, together with the Mackey restriction formula for one double coset.

## Notation

- `subgroupOfRep hKU ρ` is a representation `ρ` of `K ≤ U` viewed as a representation of
  `K.subgroupOf U`, and `coindOfLe hKU ρ` is its coinduction to `U`.
- `coindOfLe_apply_apply`, `coindV_apply_mul` and `coindOfLe_extendByZero` record the action by
  right translation, the equivariance of the functions, and the equivariance of the extension by
  zero `extendByZero` of `Langlands.Representation.Clifford.Coinduction`.

## Intertwining

- `exists_intertwines_of_intertwines_coindOfLe`: for `K` of finite index in `U`, if `y ∈ G`
  intertwines the coinduction of `ρ` with itself, then some element `a y b` with `a, b ∈ U`
  intertwines `ρ` with itself. A nonzero intertwiner `Φ` does not vanish on some translate
  `π(b) e(w)` of an extension by zero, by `sum_coind_extendByZero`; its value at some `a ∈ U`
  defines `S(w) = Φ(π(b) e(w))(a)`, and the identity `e(ρ(k) w) = π(k) e(w)` shows that `S` is a
  nonzero intertwiner at `b⁻¹ y a⁻¹`.
- `intertwines_coindOfLe_of_intertwines`: if `y` intertwines `ρ` with itself and
  `D = y⁻¹Ky ∩ K` has finite index in `K`, then `y` intertwines the coinduction of `ρ` with
  itself. For a nonzero intertwiner `S` of `ρ` at `y`, the map
  `Φ(F)(x) = ∑_{s ∈ D\K} ρ(s)⁻¹ S F(y s x y⁻¹)`, the term being zero when `y s x y⁻¹ ∉ U`, is
  well defined on the cosets, lands in the coinduction, intertwines at `y`, and sends the
  extension by zero of `w` to a function with value `S w` at `1`.
- `intertwines_of_equiv`: intertwining is invariant under equivalence of the two
  representations.
- `intertwines_of_intertwines_subgroupOfRep`: intertwining of `subgroupOfRep hKΓ ρ` inside the
  group `Γ` gives intertwining of `ρ` in `G` at the same element.

## Dimension

`finiteDimensional_coindV` and `finrank_coindV`: coinduction from a finite-index subgroup of a
finite-dimensional representation is finite-dimensional, of dimension the index times the
original dimension (from `Langlands.FiniteRepresentation.rank_induce`).

## A split occurrence

`exists_split_of_equiv_coindOfLe`: if the restriction to `U ≤ Γ` of a representation `π` of `Γ`
is equivalent to the coinduction of `σ` from `H ≤ U`, then `σ` is a direct summand of the
restriction of `π` to `H`. The inclusion is the inverse equivalence applied to the extension by
zero, and the retraction is evaluation at `1` after the equivalence.

## Mackey restriction for one double coset

`coindRestrictEquiv`: if `P, U ≤ Γ`, every element of `Γ` is a product `p u` with `p ∈ P` and
`u ∈ U`, and `P ∩ U ⊆ Q` with `Q ≤ P` and `Q ≤ U`, then the restriction to `U` of the
coinduction of `σ` from `P` to `Γ` is equivalent to the coinduction of `σ|Q` from `Q` to `U`. The
map restricts functions from `Γ` to `U`. Its inverse sends `g` to `p u ↦ σ(p) g(u)`, which is
well defined because two factorizations `p u = p' u'` differ by an element `p'⁻¹ p = u' u⁻¹` of
`Q`.
