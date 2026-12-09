# The product formula for the local restrictions of an adelic inducing character

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetLocalCharacters` shows that the inducing
character `Ω = ω' δ_B^{1/2}` of the restricted product `H̃_*` of local subgroups `H v` is the
restricted product of its local restrictions `λ_v`. It is used to build elements of the global
induced space of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1,
p. 109) as restricted tensor products of local functions. All declarations are in the namespace `Langlands.KazhdanPatterson`.

The setting is a restricted product cocycle `D` over the tame levels of a number field `K`
(lifted levels `L v`, projection `p = kpNumberFieldAdelicProjection D` to `GL_r(𝔸_K)`), subgroups
`H v` of the local covers whose restricted product `kpAdelicLocalProduct D H` lies in the preimage
of the Borel subgroup (`hB`), and a character `ω'` of that restricted product.

## Basic facts

- The component at `v` of `p(D.coverMap x)` is the projection of `x v`
  (`kpAdelicGLEval_projection_coverMap`, module `KPPlaceSetSplit`).
- `borelHalfModulus_coverMap_eq_one` (theorem): if `x v ∈ L v` at the tame places, `x v = 1` at the
  other places, and `D.coverMap x` lies over the diagonal torus, then `δ_B^{1/2}(D.coverMap x) = 1`.
  The diagonal entries of the projection are ideles that are units at every finite place and `1`
  at the infinite places (which are not tame), hence of absolute value `1`.
- `coverMap_mem_kpAdelicLocalProduct` (theorem): the image of a family with `x v ∈ H v` lies in the
  restricted product of the `H v`.

## The characters

- `kpAdelicSphericalCharacter D H hB ω'`: the character `Ω = ω' · δ_B^{1/2}` of the restricted
  product of the `H v` (`coe_kpAdelicSphericalCharacter`).
- `kpLocalSphericalCharacter_eq_comp` (theorem): the local character
  `λ_v = kpLocalSphericalCharacter D H hB ω' v` is the restriction of `Ω` along the local embedding
  `kpLocalSubgroupEmbedding D H v`.

## The product formula

Let `ω'` be continuous for the adelic topology `D.adelicTopology`, and let the restricted product
of the `H v` lie in the preimage of the diagonal torus (`hT`).

- `exists_finset_coverMap_eq_one_of_continuous` (theorem): there is a finite set `T` of places such
  that `ω'` is trivial on the images of the families `x` with `x v ∈ L v ∩ H v` for all `v` and
  `x v = 1` for `v ∈ T`. These images form a subgroup, and by continuity they lie, for a suitable
  `T`, in the preimage under `ω'` of the disc `‖z - 1‖ < 1/2`; the only `z ∈ ℂˣ` all of whose powers
  lie in that disc is `1` (`complex_eq_one_of_forall_norm_pow_sub_one_lt`).
- `exists_finset_kpAdelicSphericalCharacter_coverMap_eq_one` (theorem): such a `T` can be taken to
  contain the places that are not tame, and then `Ω` itself is trivial on these images, by the
  previous theorem and `borelHalfModulus_coverMap_eq_one`.
- `kpLocalSphericalCharacter_productFormula` (theorem): **product formula.** For every family `x`
  with `x v ∈ H v` for all `v`, `λ_v(x v) = 1` for almost all `v`, and
  `∏ᶠ_v λ_v(x v) = Ω(D.coverMap x)`. The family `x` is the product of its components at the
  finitely many places of `T` and at those where `x v ∉ L v` (each a single-place family, where
  `Ω` takes the value `λ_v(x v)`) and of a family to which the previous theorem applies.
- `exists_finset_kpLocalSphericalCharacter_eq_one` (theorem): there is a finite set `T` of places
  containing the places that are not tame such that, for `v ∉ T`, `λ_v` is trivial on
  `L v ∩ H v`.
