# Compact averages of smooth functions on a finite central covering

Let `π : E → G(𝔸)` be a finite central covering, `B` a compact subgroup of `E`
with a finite Borel measure `ν`, and `a` a continuous function on `B`. The
right compact average of a function `φ` on `E` is
`coverRightCompactKernelAverage B ν a φ`, defined in
`Langlands.Covering.CentralCoverCompactKernelAverage` by

\[
(A_a\varphi)(x)=\int_B a(k)\,\varphi(xk)\,d\nu(k).
\]

The module shows that `A_a` preserves every property that defines the smooth
automorphic sections of `Langlands.Covering.CentralCoverSmoothEisensteinStatements`:
continuity, smoothness on the covering, a finite level (after shrinking it),
annihilation by a central ideal, left invariance and left quasi-invariance, and
moderate growth. When `B` is the preimage of the archimedean part of an Iwasawa
compact and `a` is the isotypic weight of a finite-dimensional representation
of `B`, the average of a smooth torus section is a compact-finite torus
section. These are the isotypic projections that pass from smooth torus
sections to the compact-finite sections of
`Langlands.Covering.CentralCoverTorusCommonDomainStatement`.

## Left translation

The first section concerns the left translate `y ↦ φ(x y)` of a function `φ`
on the covering.

- `IsArchimedeanSlice.leftTranslate` and `IsArchimedeanSlice.of_leftTranslate`:
  a function on the archimedean group is a slice of `φ` at `x e` exactly when
  it is a slice of the left translate at `e`. Both directions are
  associativity, `x (e z) = (x e) z`, inside the eventual statement that
  defines a slice.
- `IsSmoothFunction.leftTranslate`: the left translate of a smooth function is
  smooth with the same finite level. Continuity is composition with left
  multiplication; the slice at `e` is the slice of `φ` at `x e`; and right
  invariance under the level is unchanged, since left and right translations
  commute.
- `IsCenterFinite.leftTranslate`: an ideal of the center of the enveloping
  algebra that annihilates every slice of `φ` annihilates every slice of the
  left translate, again because those slices are slices of `φ`.

## Averages

From here on `G` is locally of finite type, `π` is a finite central covering,
`B` is a compact subgroup with a finite Borel measure `ν`, and `a` is
continuous on `B`.

- `continuous_coverRightCompactKernelAverage`: `A_aφ` is continuous when `φ`
  is. The map `(x, k) ↦ a(k) φ(x k)` is jointly continuous; currying it gives
  a continuous map from `E` into the continuous functions on `B` with the
  uniform norm. Integration against `ν` is a continuous linear functional on
  that space, of norm at most `ν(B)`, and `A_aφ` is its composition with the
  curried map.
- `exists_isFiniteLevelSubgroup_conj_le`: every finite level `L` contains a
  finite level `L'` with `k⁻¹ l k ∈ L` for all `k ∈ B` and `l ∈ L'`. The
  subgroup `L'` is the intersection of the conjugates `k L k⁻¹` over `k ∈ B`.
  It lies in `L`, so its elements have trivial archimedean component under
  `π`. It contains a neighbourhood of `1` within the preimage of `G(𝔸_f)`:
  take an open neighbourhood `U` of `1` inside the neighbourhood that
  witnesses the level `L`. The conjugation map `(k, l) ↦ k⁻¹ l k` sends
  `B × {1}` into `U`, so the tube lemma for the compact sets `B` and `{1}`
  gives an open neighbourhood `O` of `1` with `k⁻¹ O k ⊆ U` for all `k ∈ B`. If
  `l ∈ O` has trivial archimedean component, so does each `k⁻¹ l k`, which
  therefore lies in `L`. The same argument appears as a private lemma
  of `Langlands.Covering.CentralCoverCompactKernelAverage`; the module states
  it publicly.
- `isRightInvariantUnder_coverRightCompactKernelAverage`: if `φ` is right
  invariant under `L` and `k⁻¹ l k ∈ L` for all `k ∈ B` and `l ∈ L'`, then
  `A_aφ` is right invariant under `L'`. Inside the integral,
  `x l k = x k (k⁻¹ l k)`.
- `exists_slice_coverRightCompactKernelAverage`: for smooth `φ` and a point
  `e`, the average has a slice `g` at `e`, a smooth function on the
  archimedean group, and every element `D` of the enveloping algebra whose
  value vanishes at `1` on all right translates `φ(e · k)`, `k ∈ B`, of the
  left translate also kills `g` at `1`. This is the integrated-slice theorem
  `coverLeftIntegratedSlice` of `Langlands.Covering.CentralCoverLeftIntegratedSlices`,
  applied to the left translate of `φ` by `e`, the inclusion of `B` in `E`, the
  weight `a` and the measure `ν`. Its slice is converted to a slice of the
  average by associativity.
- `isSmoothFunction_coverRightCompactKernelAverage`: the average of a smooth
  function is smooth. Continuity, the slices and the level `L'` come from the
  three preceding results.
- `coverRightCompactKernelAverage_center_slice` (for connected reductive `G`):
  a central element `z` that kills every slice of `φ` at `1` kills every slice
  of `A_aφ` at `1`. The value of `z` on a slice is the covering's enveloping
  value of `z` (`coverEnvelopingValue_of_slice`), which does not depend on the
  slice (`Langlands.Covering.CentralCoverEnvelopingAction`). So it suffices to
  treat the slice from `exists_slice_coverRightCompactKernelAverage`. By its
  annihilation clause one needs the value of `z` at `1` on each right
  translate `φ(e · k)` to vanish. For a central element this value equals the
  value at `k` on the left translate (`coverEnvelopingValue_rightTranslate_center`
  of `Langlands.Covering.CentralCoverSmoothRightTranslation`). That is the value of
  `z` on a slice of `φ` at `e k`, which is zero.
- `isCenterFinite_coverRightCompactKernelAverage`: an ideal of finite
  codimension in the center that annihilates `φ` annihilates `A_aφ`, by the
  previous result applied to each of its elements.
- `coverRightCompactKernelAverage_mul_left` and
  `isLeftInvariantUnder_coverRightCompactKernelAverage`: an identity
  `φ(x g) = c φ(g)` for all `g` passes to `A_aφ`, since left translation
  commutes with right averaging; with `c = 1` this gives left invariance under
  a subgroup.
- `hasModerateGrowth_coverRightCompactKernelAverage`: moderate growth with
  respect to a matrix representation `ρ` of `G` passes to `A_aφ`. The core is a
  bound `‖φ(e k)‖ ≤ M ‖π e‖_ρ^r` uniform in `k ∈ B`, for the adelic source norm
  `‖·‖_ρ`. If `ρ` has dimension zero, the adelic matrix is the identity of the
  empty matrix ring and the bound is the growth bound of `φ` itself. Otherwise
  the growth bound of `φ` is a function of moderate growth on `G(𝔸)`, and
  `HasModerateGrowthFunction.exists_compact_mul_le_height` of
  `Langlands.Global.AdelicEisensteinGrowthBound`, applied to the
  compact image `π(B)`, bounds it at `π e · π k` by a multiple of a power of
  the height of `π e`. That height is a fixed positive multiple of the source
  norm. Integrating the uniform bound against `|a|` gives moderate growth of
  `A_aφ`, with constant `(∫|a| dν + 1) M`.
- `coverRightCompactKernelAverage_mem_coverSmoothSectionsAtLevel` (for
  connected reductive `G`): averaging carries `coverSmoothSectionsAtLevel` for
  the level `L` and the central ideal `J` into the same space for a level `L'`
  whose conjugates by `B` lie in `L`, with the same `J`. Each defining clause is
  one of the results above.

## Torus sections

- `coverRightCompactKernelAverage_mem_coverSmoothTorusSections` (for connected
  reductive `G`): averaging over any compact subgroup preserves
  `coverSmoothTorusSections` for a subgroup `H` and a character `χ`. The
  automorphy clauses are the results above. The equivariance
  `φ(h g) = c(h) φ(g)`, where `c(h)` is `χ(h)` times the half-modulus of `P` at
  `π h`, passes by `coverRightCompactKernelAverage_mul_left`.
- `finiteDimensional_span_isotypicWeight_translates`: for a continuous matrix
  representation `τ` of dimension `n` of a topological group, the left
  translates `t ↦ w(k⁻¹ t)` of the isotypic weight
  `w(t) = n · conj(tr τ(t))` (`isotypicWeight` of
  `Langlands.Representation.Archimedean.CompactIsotypicProjection`) span a
  finite-dimensional space. Expanding the trace of `τ(k⁻¹) τ(t)` writes each
  translate as a combination of the `n²` conjugated matrix coefficients
  `t ↦ conj(τ(t)_{ji})`.
- `coverRightCompactKernelAverage_mem_coverCompactFiniteTorusSections`: let `B`
  be the preimage in `E` of the archimedean part of the Iwasawa compact `K`,
  assumed compact, with a finite left-invariant Borel measure `ν`. For a
  continuous matrix representation `τ` of `B`, the average of a smooth torus
  section against `isotypicWeight τ` lies in `coverCompactFiniteTorusSections`.
  It is a smooth torus section by the previous theorem. Its right translates by
  `B` span a finite-dimensional space by
  `InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage` of
  `Langlands.Covering.CentralCoverCompactKernelAverage`, whose hypothesis is
  the finite-dimensionality just proved.
