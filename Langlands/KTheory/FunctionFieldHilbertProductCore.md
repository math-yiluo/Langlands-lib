# Reduction of the function-field product formula to the rational field

The module `Langlands.KTheory.FunctionFieldHilbertProductCore` reduces the product
formula for Hilbert symbols on a function field `F`, with second entry a rational
parameter `t` of `F`, to the same formula on the rational function field `k(t)`.
The tool is the norm compatibility of the local symbols, so that the symbols on `F`
become symbols on `k(t)` of norms. On `k(t)` itself the formula comes from Weil's
reciprocity law for the tame symbols, Bass and Tate, *The Milnor ring of a global
field*, Algebraic K-theory II (Springer LNM 342, 1973), §5, Theorem (5.6)′,
printed p. 380; this module does not treat the rational field.

## Regrouping by restriction

Let `L/K` be a finite extension of fields with compatible `k`-algebra structures.

- `curvePlacesAboveEmbedding v` is the inclusion of the subtype
  `CurvePlacesAbove k L v` into `AlgebraicCurve.Place k L`, and
  `curvePlacesAboveFinset v` is its image as a finite set (the subtype is finite by
  the instance in `Langlands.Global.CurvePlaceCompletedProduct`).
- `mem_curvePlacesAboveFinset` proves that a place `w` of `L` lies in this set
  exactly when its restriction `curvePlaceRestriction w` is `v`, by
  `curvePlaceRestriction_eq_iff`.
- `finprod_eq_finprod_curvePlacesAbove` proves, for `f` on the places of `L` with
  finite multiplicative support,

  `∏ᶠ w, f w = ∏ᶠ v, ∏_{q : CurvePlacesAbove k L v} f q`.

  Both sides are finite products over the support of `f` and its image under
  restriction; `Finset.prod_fiberwise_of_maps_to` splits the left side into fibers
  of restriction, and each fiber of the support differs from the full fiber
  `curvePlacesAboveFinset v` only by factors equal to `1`.

## The rational parameter

Let `k` be finite and `F` a function field over `k` with its given `RatFunc k`
structure, separable over `RatFunc k`. `ratFuncXUnit k` is the variable `X` as a
unit of `RatFunc k`. `finprod_curvePlaceHilbertSymbol_ratFunc` proves, for a
unit `a` of `F`, assuming primitive `n`-th roots of unity in `RatFunc k` and in `F`
and finite support of both families of symbols,

`∏ᶠ_w (a, X)_w = ∏ᶠ_v (N_{F/k(X)} a, X)_v`

over the places `w` of `F` and `v` of `k(X)`, the right side carried from
`μ_n(k(X))` to `μ_n(F)` by `restrictRootsOfUnity`. The proof regroups the left side
by `finprod_eq_finprod_curvePlacesAbove`, moves `restrictRootsOfUnity` inside the
finite product by `MonoidHom.map_finprod`, and identifies each fiber product with
`prod_curvePlaceHilbertSymbol_above` from
`Langlands.KTheory.FunctionFieldHilbertNormFiber`.
