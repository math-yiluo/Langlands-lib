# Congruence subgroups of the separable additive depth models

Module `Langlands.GroupScheme.IntegralModel.SeparableDepthCongruence`,
namespace `Langlands.GroupScheme.IntegralModel`.
All declarations are at arbitrary universes `u` (rings and groups) and `w` (the extension
field).

## Setting

For a local domain `R` with fraction field `K`, `matrixVector R K n B` (module
`MatrixVector`) is the polynomial vector group `𝔾_a^n` over `R` whose generic fibre is
identified with `𝔾_a^n` over `K` by the invertible matrix `B`; `sectionCoordinates` are the
coordinates of a section of `𝔾_a^n`. `M.congruenceKernelAt k` is the kernel of reduction
modulo `𝔪^k` on integral sections and `M.congruenceSubgroupAt k` its image in the generic
points.

For a field `K` with a surjective valuation `v : K → ℤₘ₀` whose valuation ring is Henselian,
a finite separable extension `L` and a `K`-basis `b₀` of `L`,
`separableDepthVector v hH L hv b₀ r` (module `SeparableDepthVector`) is a `matrixVector`
model whose integral points correspond to the depth lattice
`henselianSeparableDepthLattice v hH L r = {x ∈ L : r ≤ w(x)}`, `w` being the prolongation
`henselianSeparableAddValuation` of `v` normalized by `w(K^×) = ℤ`.
`separableIsoDepthModel` (module `SeparableIsoDepth`) transports it along a generic
isomorphism `e : U ≅ 𝔾_a^d` by `retarget` (module `SemilinearExtension`).

These are the additive models of the root groups of nonmultipliable roots in Kaletha–Prasad,
*Bruhat–Tits theory: a new approach* (2023), §C.2 and Proposition C.5.1, whose congruence
property `𝒰_{a,x,r}(𝔪^n) = U_{a,x,r+n}` is used in the proof of Proposition 8.5.16. The results
below prove it for these models.

## Statements

- `matrixVector_mem_congruenceKernelAt`: an integral section of `matrixVector R K n B` is
  in the `k`-th congruence kernel if and only if all its coordinates lie in `𝔪^k`.
- `matrixVector_mem_congruenceSubgroupAt`: a generic point `g` is in the `k`-th congruence
  subgroup if and only if its coordinates are `B *ᵥ a` for an integral column `a` with all
  entries in `𝔪^k`.
- `retarget_congruenceSubgroupAt`: for a model `Q` and a generic isomorphism `e`,
  `(Q.retarget e).congruenceSubgroupAt k` is the image of `Q.congruenceSubgroupAt k`
  under `e`.
- `exists_valuationSubring_uniformizer`: a surjective `v : K → ℤₘ₀` has an integral element
  `ϖ` with `v ϖ = exp (-1)`, and `𝔪^k = (ϖ^k)` for every `k`.
- `separableDepthVector_coords_eq_iff`: the coordinates of `g` equal the depth basis matrix
  applied to `c` if and only if `c` is the coordinate vector, in the depth-lattice basis
  `henselianSeparableDepthFieldBasis`, of the field point `separableDepthVectorPoint g`.
- `separableDepthVector_congruenceSubgroupAt`: for `k : ℕ+`,
  `(separableDepthVector v hH L hv b₀ r).congruenceSubgroupAt k =
  (separableDepthVector v hH L hv b₀ (r + k)).integralPoints`.
- `separableIsoDepthModel_congruenceSubgroupAt`: the same equality for
  `separableIsoDepthModel v hH L hv b₀ e`.

## Implemented proof

`matrixVector_mem_congruenceKernelAt`: the reduction modulo `𝔪^k` of a section, followed by
the identification `VectorGroup.baseChangeIso` of the base-changed vector group with the
vector group over `R/𝔪^k`, has as coordinates the images of the coordinates of the section
(`VectorGroup.sectionCoordinates_baseChange`). That identification is injective on points,
and a section of a vector group is the identity exactly when its coordinates vanish; an
element of `R` maps to zero in `R/𝔪^k` exactly when it lies in `𝔪^k`. The congruence
subgroup then follows from `matrixVector_integralPointMap`, which writes the generic
coordinates of a section as `B` applied to its integral coordinates.

`retarget_congruenceSubgroupAt` holds because retargeting keeps the integral group scheme,
hence its congruence kernels, and composes generic evaluation with `e`
(`retarget_integralPointMap`).

`exists_valuationSubring_uniformizer` makes the value group cyclic and nontrivial, as in
`integerValuationSubring_isDiscreteValuationRing`, chooses `ϖ` with `v ϖ = exp (-1)` by
surjectivity, identifies it as a uniformizer (`generator_eq_exp_neg_one_of_surjective`) and
uses `Valuation.IsUniformizer.is_generator` and `Ideal.span_singleton_pow`.

`separableDepthVector_congruenceSubgroupAt`: let `x` be the field point of `g` and
`t = ϖ^{-k}`. By the congruence description and `separableDepthVector_coords_eq_iff`, `g` is
in the congruence subgroup if and only if every depth-basis coordinate of `x` is the image of
an element of `(ϖ^k)`, that is, if and only if `t` times every coordinate is integral. Since
`w(t) = -k` (`henselianSeparableAddValuation_base`), `x` lies in the depth-`(r + k)` lattice
if and only if `t x` lies in the depth-`r` lattice, and by
`henselianSeparableDepthFieldBasis_mem_iff` this holds if and only if the depth-basis
coordinates of `t x`, which are `t` times those of `x`, are integral.
`separableIsoDepthModel_congruenceSubgroupAt` combines this with
`retarget_congruenceSubgroupAt` and `retarget_integralPoints`.
