# Weight filtrations of chart coordinates and root elements

For a chart `C` over the separable closure `Ω` of a nonarchimedean local field,
and root elements `e : C.RootElements` (module `OriginIwasawa`), this module
proves how brackets with toral vectors, linear forms on the characters, and root
elements interact with the chart coordinates `C.expand`.

## Toral brackets and weights

The bracket and decomposition formulas come from [strict depth increase](FacetStrictLatticeBracketProof.md).

- `Chart.lie_expand_toral_root C T b` gives `⁅expand (T, 0), C.root b⁆ = T (root b) • C.root b`.
  It follows from `PinnedOrbit.toral_bracket` for the pinned root vector, base
  change of the bracket (`Lie.kernelBaseChangeLinearEquiv_lie`), and
  compatibility of the adjoint action with brackets (`Lie.adjoint_lie`).
- By `Chart.expand_parts C X`, every vector is its toral part plus the combination of the
  chart root vectors with its root coordinates.
- By `Chart.hasWeight_toral` and `Chart.hasWeight_root`, toral vectors have weight
  `0`, and the root vector of `b` has weight `root b`.

## Filtrations by a linear form

An integral linear form `θ : D.X →ₗ[ℤ] ℤ` and `j : ℤ` determine two submodules.

- In `Chart.above θ j` the toral part vanishes if `0 < j`, and the coordinate at
  `b` vanishes if `θ (root b) < j`.
- In `Chart.deg θ j` the toral part vanishes if `j ≠ 0`, and the coordinate at
  `b` vanishes if `θ (root b) ≠ j`.

`Chart.deg_le_above`, `Chart.above_mono` and `Chart.HasWeight.mem_deg` relate
them.

## Root elements on the filtration

- By `RootElements.coeff_above` and `RootElements.coeff_deg`, the coefficient
  `D_{a,n}` raises the filtration by `n · θ (root a)`. This follows from the
  `weight` field on each summand of `Chart.expand_parts`.
- By `RootElements.adjoint_sub_mem_above`, if `θ (root a) ≥ 0`, then
  `Ad(x_a(s)) X - X` lies deeper than `X` by `θ (root a)`.
- By `RootElements.adjoint_mem_deg`, if `θ (root a) = 0`, then `x_a(s)` preserves
  each degree.
- By `RootElements.prod_inv`, the inverse of an ordered product of root elements
  is the reversed product with negated parameters.
- `RootElements.prod_sub_mem_above` and `RootElements.prod_mem_deg` extend
  the filtration and grading estimates to products by induction on the list.

## Integrality

- By `Chart.mem_splitStabilizer_zero`, if `Ad(g)` and `Ad(g⁻¹)` preserve the
  integral vectors, then `g` stabilizes the bounds at the origin.
- By `RootElements.splitBound_adjoint` and `RootElements.elem_mem`, a root element
  with integral parameter preserves integral vectors, so it lies in the
  stabilizer. This uses the `integral` field and the expansion.

## Reducedness

- By `Chart.root_ne_nsmul`, for `n ≥ 2`, `n • root a` is neither a root nor zero.
  This follows from reducedness of the root datum of the pinning,
  transported by `C.L`.
- By `Chart.eq_zero_of_hasWeight_nsmul`, a vector of weight `n • root a`
  (`n ≥ 2`) is zero.
- By `RootElements.adjoint_toral`, if `T (root a) = 0`, then `x_a(s)` fixes
  `expand (T, 0)`. The first-order term is `s • ⁅C.root a, expand (T, 0)⁆ = 0`,
  and the higher terms have weight `n • root a` with `n ≥ 2`.
