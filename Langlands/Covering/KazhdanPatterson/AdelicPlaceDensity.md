# Dense sets of adelic cover elements prescribed at one place

The module `Langlands.Covering.KazhdanPatterson.AdelicPlaceDensity` proves a density statement
for adelic covers of `GL_r` over a number field. Let `σ` send each rational point `γ` to an element
of the cover over `γ`, and fix a place `v`. Then the elements `e` of the cover such that `σ γ * e`
has trivial base coordinate at `v`, for some rational `γ`, form a dense set.

The use is the following. Let `φ` be a continuous function on the cover with
`φ (σ γ * e) = φ e`, and suppose `φ` vanishes on every element whose base coordinate at `v` is
`1`. Then `φ` vanishes on this dense set, so `φ = 0`. Kazhdan and Patterson use a density step of
this kind in the proof of their Theorem II.2.5 (Metaplectic forms, Publ. Math. IHÉS 59, 1984,
§II.2, p. 125), where a linear form vanishing on a dense family of translates is shown to vanish.
The module proves the one-place statement above, which follows from weak approximation at the
single place `v`.

## Declarations

### The abstract lemma

`Langlands.dense_setOf_mem_of_map_mul` concerns a topological monoid `E` with continuous
multiplication, a topological group `G`, a topological monoid `L`, and

- a map `c : E → G`,
- a continuous monoid homomorphism `j : L →* E`,
- an open map `p : L → G`,

with `c (e * j x) = c e * p x` for all `e` and `x`. It states that for every dense subset `S` of
`G` the set `{e | c e ∈ S}` is dense in `E`.

Proof. Let `U` be a nonempty open subset of `E` and `e ∈ U`. The set `V` of `x ∈ L` with
`e * j x ∈ U` is open, by the continuity of `j` and of the multiplication, and contains `1`. Its
image `p V` is open, so `c e * p V` is a nonempty open subset of `G` and meets `S`, say in
`c e * p x` with `x ∈ V`. Then `e * j x` lies in `U`, and `c (e * j x) = c e * p x` lies in `S`.

### Restricted products of local covers

For `D : RestrictedProductCocycleData K A`, a family of central cocycles on groups `G i` that are
trivial on the subgroups `K i`, the cover `D.cocycle.Extension` of the restricted product carries
the quotient topology `D.adelicTopology`.

- `RestrictedProductCocycleData.placeCoordinate i`, the one definition of the module, is the base
  coordinate at the index `i`, `e ↦ e.right i`, as a monoid homomorphism
  `D.cocycle.Extension →* G i`. It is multiplicative because the projection of the cover is a
  homomorphism. `placeCoordinate_apply` records `D.placeCoordinate i e = e.right i`.
- `RestrictedProductCocycleData.placeCoordinate_localEmbedding`: the base coordinate at `i` of
  `D.localEmbedding i x` is the projection of `x` to `G i`. Here `D.localEmbedding i` includes the
  local cover at `i`, and the statement is read off from `localEmbedding_right`, which computes the
  base coordinates of `D.localEmbedding i x`.
- `RestrictedProductCocycleData.dense_setOf_placeCoordinate_mem` assumes that the index type is
  nonempty, that the local covers are topological groups, and that the lifted levels are open at
  all but finitely many indices (`hOpen`). It fixes an index `i` such that `G i` is a topological
  group and the projection of the local cover at `i` is an open map. For every dense subset `S` of
  `G i`, the set of `e` with `D.placeCoordinate i e ∈ S` is dense in the adelic topology. This is
  the abstract lemma with `c = D.placeCoordinate i`, `j = D.localEmbedding i` (continuous by
  `continuous_localEmbedding`) and `p` the local projection. The identity
  `c (e * j x) = c e * p x` holds because `placeCoordinate i` is a homomorphism, by the previous
  item. The adelic cover is a topological group by `adelic_isTopologicalGroup`.

### Number fields

Let `K` be a number field, with places `KTheory.NumberFieldPlace K` and completions
`KTheory.placeCompletion K v`.

- The instances `kpNumberFieldPlaceIsTopologicalDivisionRing` and `kpNumberFieldPlaceT1Space` say
  that every completion is a topological division ring and a `T₁` space. They are read off from
  the completions at finite and infinite places.
- `kpNumberField_denseRange_algebraMap`: `K` is dense in each completion. At a finite place this
  is the density of `K` in the completion of `K` for the absolute value of the place. At an
  infinite place it is `InfinitePlace.Completion.denseRange_coe`.
- `kpNumberField_denseRange_generalLinear_map`: `GL_r(K)` is dense in `GL_r(K_v)`. This is the
  case of a single place of the Library lemma
  `Langlands.Global.denseRange_generalLinear_of_denseDiagonal`, followed by the evaluation at that
  place.

### The adelic covers with the tame levels

Fix `n` with `NeZero n` and `D : RestrictedProductCocycleData (adelicTameLinearLevel …) A`, the
data of an adelic cover of `GL_r` over `K` with the tame levels of `kpNumberFieldTamePlaces n`.
`kpNumberFieldAdelicProjection D` is its projection to `AdelicGL K r`.

- `placeCoordinate_eq_of_kpNumberFieldAdelicProjection_eq_rational`: if the projection of `e` is
  the rational point `AdelicGL.rational K r γ`, then the base coordinate `D.placeCoordinate v e`
  of `e` at every place `v` is the image of `γ` in `GL_r(K_v)`. The proof writes the base coordinates as the inverse of
  `kpNumberFieldAdelicLinearHomeomorph` applied to the projection. It then uses
  `kpNumberFieldAdelicLinearHomeomorph_diagonal`, which identifies the rational points with the
  image of the rational diagonal of the restricted product.
- `kpNumberField_dense_setOf_exists_placeCoordinate_rational_mul_eq_one` makes the following
  assumptions:
  - the local covers are topological groups and the lifted levels are open at all but finitely
    many places (`hOpen`);
  - `v` is a place at which the projection of the local cover is an open map;
  - `σ` is a map from `RationalGL K r` to the cover with
    `kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ` for every `γ`.

  It states that the set of `e` such that `D.placeCoordinate v (σ γ * e) = 1` for some `γ` is
  dense in the adelic topology. Proof: by `dense_setOf_placeCoordinate_mem` and
  `kpNumberField_denseRange_generalLinear_map`, the elements `e` with
  `D.placeCoordinate v e = γ_v` for some rational `γ` are dense. For such `e`, the base coordinate
  of `σ γ⁻¹ * e` at `v` is `(γ⁻¹)_v γ_v = 1`, by the previous item and because
  `placeCoordinate v` is a homomorphism.

The map `σ` need not be a homomorphism. In the number field covers of Kazhdan and Patterson the
assumptions hold with `σ` the rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`
and the hypotheses `hOpen` and `hπ` of the Library's statement of Theorem II.2.5 (a local
homeomorphism is an open map).
