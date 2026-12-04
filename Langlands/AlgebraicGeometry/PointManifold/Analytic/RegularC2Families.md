# Twice differentiable families of complex points of schemes

The module `Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families` defines when a
family of complex points of a scheme over `ℂ`, indexed by a complex normed space, depends
twice complex differentiably on the parameter, and proves the closure properties used to build
analytic local group laws from abelian schemes: composition with morphisms, testing on an affine
open or after a closed immersion, pairing into products and fibre products, and passage to and
from regular charts. The scheme need not be affine or smooth; the definition only uses values
of local regular functions.

The order `2` is the regularity the analytic constructions downstream need (a `C²` local
group law); the arguments work verbatim for any order.

## Local values

The Library's `localValue X U a p` (in `PointManifold.SmoothSchemeTangent`) is the value at the
complex point `p` of a section `a` over the open `U`, and `0` when `p` lies outside `U`. This
module adds:

- `localValue_zero`, `localValue_pow`: values of `0` and of powers;
- `localValue_res`: compatibility with restriction to a smaller open containing the point;
- `localValue_appLE`: the value of `f^* a` (as `f.left.appLE U W e a`) at `p` is the value of `a`
  at `p ≫ f`;
- `localValue_ne_zero`: a section does not vanish at points of its basic open;
- `localValue_top_eq`: on an affine scheme, the value of a global function is its regular
  evaluation `Analytic.regularEvaluation` at the corresponding ring point.

## The point topology

With the Library's topology `rationalSchemeTopology` on complex points:

- `continuous_rationalPointEquiv`, `isInducing_regularEvaluation`,
  `continuousAt_iff_regularEvaluation`: on an affine scheme the topology is induced by the
  evaluations of all global functions (through `rationalPointTopology_eq_rationalSchemeTopology`,
  `affineSchemePointHomeomorph` and `AlgPoint.isEmbedding_evaluation`);
- `isOpen_setOf_mem`: the points lying in an open subscheme `U` form an open set (they are the
  image of the open embedding of the points of `U`).

## Regular `C²` families

`RegularC2At y t₀`, for `y : T → RationalPoint ℂ X`, means: `y` is continuous at `t₀`, and for
every open `U` containing `y t₀` and every `a ∈ Γ(X, U)`, the function `t ↦ localValue X U a (y t)`
is `C²` at `t₀`. Continuity is part of the definition: it guarantees that `y t` stays in `U` for
`t` near `t₀`, so the condition is a germ condition.

Basic properties (namespace `RegularC2At`): `continuousAt`, `contDiffAt`, `eventually_mem`,
`congr` (invariance under eventual equality), `comp_hom` (composition with a morphism over `ℂ`,
by the Library's `localValue_comp` and `continuous_rationalSchemePointMap`), `comp_contDiffAt`
(reparametrisation by a `C²` map), and `regularC2At_const`.

## Criteria

- `regularC2At_of_isAffine`: on an affine scheme it suffices that the values of global functions
  are `C²`. Continuity follows from `continuousAt_iff_regularEvaluation`. For a local section `a`
  over `U ∋ y t₀`, choose a basic open `D(f) ⊆ U` containing `y t₀`
  (`IsAffineOpen.exists_basicOpen_le`); since `Γ(X, D(f))` is the localisation of `Γ(X, X)` at
  `f` (`IsAffineOpen.isLocalization_basicOpen`), the restriction of `a` is `c / fⁿ` with global
  `c`, so near `t₀` the value of `a` is a quotient of `C²` functions with non-vanishing
  denominator.
- `regularC2At_openOver`, `regularC2At_of_isAffineOpen`: if `y` eventually lies in an affine open
  `U` and the values of all sections over `U` are `C²`, then `y` is regular; the family is lifted
  to the open subscheme (`openOver`, via the Library's `exists_rationalPoint_lift` and
  `localValue_openOver`) and the affine criterion is applied there.
- `RegularC2At.of_comp_closedImmersion`: if `z ≫ i` is regular for a closed immersion `i`, so is
  `z`; on an affine open `V` of the target the restriction map `Γ(Y, V) → Γ(X, i⁻¹V)` is surjective
  (Mathlib's `Scheme.Hom.app_surjective`) and `i⁻¹V` is affine.

## Products and fibre products

- `RegularC2At.prodLift`: two regular families `x₁`, `x₂` pair to a regular family
  `t ↦ lift (x₁ t) (x₂ t)` in the product `X₁ ⊗ X₂` over `ℂ`. For affine opens `U₁ ∋ x₁ t₀`,
  `U₂ ∋ x₂ t₀`, the open `p₁⁻¹U₁ ∩ p₂⁻¹U₂` of the product is affine with sections
  `Γ(X₁, U₁) ⊗_ℂ Γ(X₂, U₂)`, `a ⊗ b ↦ p₁^*a · p₂^*b`
  (`Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage`,
  ported from the Anthropic Lean formalization of Fermat's Last Theorem). By induction on tensors,
  the value of every section is a sum of products of values along `x₁` and along `x₂`.
- `fiberProd u₁ u₂` is the fibre product of `u₁ : X₁ ⟶ B` and `u₂ : X₂ ⟶ B` as a scheme over `ℂ`,
  `fiberProdι` its comparison morphism to `X₁ ⊗ X₂`, and `fiberPair x₁ x₂ h` the point of the
  fibre product given by two points with the same image in `B` (`fiberPair_left`,
  `fiberPair_fiberProdι`). When `B` is separated over `ℂ`, `fiberProdι` is a closed immersion: it is
  Mathlib's `pullback.mapDesc` composed with an isomorphism.
- `RegularC2At.fiberPair`: for `B` separated, two regular families with the same image in `B`
  pair to a regular family in the fibre product (closed immersion into the product and
  `prodLift`).

## Regular charts

For an affine `X` and a Library regular chart `c : Analytic.RegularChart ℂ X d`:

- `regularC2At_chart_symm`: `v ↦ c.homeomorph.symm v` is a regular `C²` family at every point
  of the chart target (`Analytic.RegularChart.contDiffOn_inverse_evaluation`);
- `RegularC2At.contDiffAt_chart`: along a regular `C²` family through the chart source, the chart
  coordinates are `C²` (each coordinate is a quotient of global functions,
  `Analytic.RegularChart.apply_eq`).
