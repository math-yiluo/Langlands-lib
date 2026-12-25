# Torus points with trivial Weyl stabilizer

Module `Langlands.GroupScheme.Absolute.WeylRegularCentralizer`, namespace
`Langlands.GroupScheme.WeylRegularCentralizer`.

Let `H` be a connected reductive group over a field `K` with a split maximal torus
`i : T → H`, and let `t ∈ T(K)`. If no nontrivial element of the Weyl group fixes `t`, the
centralizer of `i(t)` is `T`. This is a standard fact about points of a maximal torus. The Lean
proof below deduces it from results in the Library on split reductive groups, centralizers of
groups of multiplicative type and Cartier's smoothness theorem.

## Main results

- `centralizer_of_weyl` (`K` of characteristic zero): suppose every `y ∈ H(K)` that normalizes
  `T(K)` and commutes with `i(t)` lies in `T(K)`. Then `y ∈ H(K)` commutes with `i(t)` if and
  only if `y ∈ T(K)`.
- `mem_range_of_isNormalizingPoint_refl`: a rational point normalizing `T` through the identity
  automorphism lies in `T(K)`.
- `centralizer_of_normalizing`: the same conclusion as `centralizer_of_weyl`, with the
  hypothesis "every rational point `n` normalizing `T` through an automorphism `σ`
  (`IsNormalizingPoint i n σ`) and commuting with `i(t)` has `σ = Iso.refl T`".
- `pointCentralizer_le_range` (`K` algebraically closed of characteristic zero): under the
  hypothesis of `centralizer_of_normalizing`, the centralizer subgroup functor
  `H.pointCentralizer (i(t))` is contained in `SubgroupFunctor.range i` on every test scheme,
  not only on `K`-points.

## Proof

Four private lemmas come first.

- `iso_of_normalizer`: let `M` be connected reductive with split maximal torus `i`. If every
  rational point normalizing `T(K)` lies in `T(K)`, then `i` is an isomorphism. By
  `rootDatumExistence`, each root `α` has a reflection realized by a normalizing point `n`
  with automorphism `σ`. By hypothesis `n ∈ T(K)`, so `n` centralizes `T`, and the
  uniqueness of the automorphism of a normalizing point gives `σ = id`. Then `α = s_α(α) = -α`,
  which contradicts `⟨α, α^∨⟩ = 2`. So the root set is empty, and
  `IsConnectedReductive.isIso_of_roots_eq_empty` applies. The comparison of the normalizer
  of `T(K)` with normalizing points is `normalizerPointsInfiniteField`.
- `torus_in_component`: let `k : C → H` be a closed subgroup with `C` smooth and affine and
  connected reductive identity component, and suppose `T ⊆ C`. Suppose also that every point of
  `C(K)` normalizing `T(K)` lies in `T(K)`. Then `C(K)` normalizes `T(K)`. Indeed, `T`
  factors through the identity component `C°` as a maximal torus, `iso_of_normalizer` shows
  that `T = C°`, and `C°(K)` is normal in `C(K)`.
- `commuting_subgroup`: if `y` commutes with `i(t)`, the equalizer of `i` and `i` followed by
  conjugation by `y` is a closed subgroup `D ⊆ T`
  (`homEqualizerSubgroup_isClosedRepresentable`). It is of multiplicative type, contains `t`,
  and is centralized by `y`.
- `contained_in_centralizer`: `T`, being commutative, lies in the centralizer of any `D ⊆ T`.

`centralizer_of_weyl`: let `y` commute with `i(t)`, and take `D` from `commuting_subgroup`. The
centralizer `C` of `D` in `H` is a closed subgroup (`fieldCentralizerRepresentability`). It is
smooth with connected reductive identity component (`multiplicativeTypeCentralizerReductive`),
it contains `T`, and it contains `y`. A point of `C(K)` normalizing `T(K)` centralizes
`D ∋ t`, so by hypothesis it lies in `T(K)`. Hence `torus_in_component` shows that `C(K)`
normalizes `T(K)`. In particular `y` normalizes `T(K)` and commutes with `i(t)`, so
`y ∈ T(K)`. The converse holds because `T` is commutative.

`mem_range_of_isNormalizingPoint_refl`: such a point centralizes `T`, and the centralizer of a
maximal torus is the torus (`maximalTorusCentralizer`).

`centralizer_of_normalizing` turns its hypothesis into that of `centralizer_of_weyl`. A point
normalizing `T(K)` is a normalizing point (`normalizerPointsInfiniteField`). Its automorphism
is the identity by hypothesis, so `mem_range_of_isNormalizingPoint_refl` applies.

`pointCentralizer_le_range`: the centralizer of `i(t)` is represented by a closed subgroup `C`
(`GroupScheme.pointCentralizer_isClosedRepresentable`). `C` is smooth by Cartier's theorem
(`affineCartierSmooth`) and hence reduced, so its `K`-points are dense
(`hasDenseRationalPoints_of_smooth_of_isSepClosed`).
`SubgroupFunctor.range_le_of_dense_rationalPoints` then reduces the containment in the closed
subgroup `T` to `K`-points, which `centralizer_of_normalizing` handles.
