# Residue indices of the prolonged valuation

The module `Langlands.FieldTheory.HenselianSeparableResidueIndex` computes residue indices of
the Library's prolongation of a discrete valuation to a finite separable extension. It uses
them to count residue fields of quadratic extensions of a nonarchimedean local field.

## Setting

`v : Valuation K ℤₘ₀` is a valuation of a field `K` with Henselian valuation ring (`hH`). For
some results it is also surjective (`hv`). `L/K` is a finite separable extension of degree
`n = Module.finrank K L`, and `w = henselianSeparableAddValuation v hH L` is the unique
prolongation of `v` to `L` with values in `WithTop ℝ`, which agrees with `-log v` on `K` (module
`Langlands.FieldTheory.HenselianSeparableDepthBasis` and its imports). Its restriction takes
integer values on `K^×`, and it takes every integer value there when `v` is surjective. `w_K` is its
restriction `w.comap (algebraMap K L)`. For an additive valuation `ω`, the residue index
`SU3Root.residueIndex ω = [{ω ≥ 0} : {ω > 0}]` (module
`Langlands.GroupScheme.Examples.SU3RootGradedIndex`) is the cardinality of the residue ring,
or `0` if that is infinite.

## Declarations

In the namespace `Langlands.GroupScheme.SU3Root`, for an additive valuation `ω` of a ring:

* `addValuation_comap_apply`: `ω.comap f x = ω (f x)`.
* `mul_mem_valuationBall_iff`: if `ω(u) = ρ`, then `u x ∈ {ω ≥ r + ρ} ↔ x ∈ {ω ≥ r}`.
* `residueIndex_comap_of_surjective`: restriction along a surjective ring homomorphism keeps
  the residue index. Both balls of `ω.comap f` are preimages of the balls of `ω`, and
  `AddSubgroup.relIndex_comap` with `AddSubgroup.map_comap_eq_self_of_surjective` gives the
  equality.
* `valuationStrictBall_zero_eq_of_integer_values`: if all nonzero values are integers, then
  `{ω > 0} = {ω ≥ 1}`. `valuationStrictBall_zero_eq_of_half_integer_values` and
  `valuationStrictBall_half_eq_of_half_integer_values`: if all nonzero values lie in `½ℤ`,
  then `{ω > 0} = {ω ≥ ½}` and `{ω > ½} = {ω ≥ 1}`.
* `valuationBall_one_le_valuationStrictBall_zero` and `valuationStrictBall_le_valuationBall`:
  the inclusions `{ω ≥ 1} ≤ {ω > 0}` and `{ω > r} ≤ {ω ≥ r}`.

In the namespace `Langlands.FieldTheory`:

* `henselianSeparableAddValuation_base_int`: `w` takes integer values on `K^×`.
* `mem_valuationBall_comap_algebraMap_zero_iff`: the ball `{w_K ≥ 0}` is the valuation ring
  of `v`.
* `relIndex_valuationBall_one`: `[{w ≥ 0} : {w ≥ 1}] = (residueIndex w_K)^n`, for surjective
  `v`.
* `residueIndex_of_integer_values`: if `w` takes integer values on `L^×`, then
  `residueIndex w = (residueIndex w_K)^n`.
* `residueIndex_of_half_integer_values`: if `n = 2`, `w` takes values in `½ℤ` on `L^×`, and
  some element has value `½`, then `residueIndex w = residueIndex w_K`.
* `residueIndex_comap_algebraMap_localField`: for a nonarchimedean local field `F` with its
  normalized valuation `FML.normalizedMultiplicativeValuation F`, the restriction of the
  prolonged valuation to `F` has residue index `Nat.card 𝓀[F]`.

## Proofs

**`relIndex_valuationBall_one`.** Choose `ϖ ∈ K` with `w(ϖ) = 1`
(`henselianSeparableAddValuation_exists_base_value`). The basis
`henselianSeparableDepthFieldBasis v hH L hv 0` is a `K`-basis of `L` such that `x ∈ L` has
`w(x) ≥ 0` exactly when all its coordinates are in the valuation ring of `v`
(`henselianSeparableDepthFieldBasis_mem_iff`, `mem_henselianSeparableDepthLattice`). Since the
coordinates of `ϖ⁻¹ x` are `ϖ⁻¹` times those of `x`, `w(x) ≥ 1` exactly when all coordinates
have `w_K ≥ 1`. So the coordinate isomorphism `L ≃ K^n` carries the two balls to the products
`O^n` and `P^n`, where `O = {w_K ≥ 0}` and `P = {w_K ≥ 1}`. The index of the products is
`[O : P]^n` (`AddSubgroup.index_pi`). Finally `P = {w_K > 0}` because `w_K` is integer valued,
so `[O : P] = residueIndex w_K`.

**`residueIndex_of_integer_values`.** If `w` is integer valued on `L^×`, then
`{w > 0} = {w ≥ 1}`, and the residue index of `w` is the index of `relIndex_valuationBall_one`.

**`residueIndex_of_half_integer_values`.** The tower `{w ≥ 1} ≤ {w > 0} ≤ {w ≥ 0}` gives
`(residueIndex w_K)^2 = [{w > 0} : {w ≥ 1}] · residueIndex w`
(`AddSubgroup.relIndex_mul_relIndex`). The first factor is `[{w ≥ ½} : {w > ½}]`, which is
`residueIndex w` because `½` is a value of `w`
(`SU3Root.Parameters.relIndex_valuationStrictBall`). So `(residueIndex w_K)^2 =
(residueIndex w)^2`, and `Nat.mul_self_inj` gives the equality.

**`residueIndex_comap_algebraMap_localField`.** On `F^×` the prolonged valuation is
`-log v`, which is the normalized order `FML.ord F`
(`henselianSeparableAddValuation_base`, `FML.ord_of_ne_zero`). So `{w_F ≥ 0}` is the image of
the ring of integers `FML.ringOfIntegers F` and `{w_F > 0}` is the image of its maximal ideal
(`FML.ord_nonneg_iff_mem_integer`, `FML.mem_maximalIdeal_iff_ord_pos`). The index of the
maximal ideal in the ring of integers is the cardinality of the residue field
(`Submodule.cardQuot_apply`).

## Provenance

These are instances of the standard relation `e f = n` for a finite separable extension of a
Henselian discretely valued field, here for the Library's prolonged valuation. For surjective
`v` the general results are stated by value-group hypotheses: integer values of `w` on `L^×`
(ramification index `e = 1`), giving `residueIndex w = (residueIndex w_K)^n`, and, for `n = 2`,
half-integer values with the value `½` attained (`e = 2`), giving
`residueIndex w = residueIndex w_K`. Over a general Henselian `K` the first hypothesis does not
imply that `L/K` is unramified, since the residue extension may be inseparable. Over a
nonarchimedean local field `F` with `q = #𝓀[F]`, whose residue fields are finite and perfect,
the two hypotheses for a quadratic extension are the unramified and the ramified cases, and its
residue field has `q^2` and `q` elements respectively. The proofs count balls
directly through the integral basis of the Library and do not use Mathlib's ramification theory.
They need no hypothesis on the residue characteristic.
