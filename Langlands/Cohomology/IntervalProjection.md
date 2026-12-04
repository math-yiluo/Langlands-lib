# Primitives of cocycles along the interval factor of a cylinder

Let `X : TopCat.{u}` be any topological space, `cyl X` the product `X × [0,1]` and
`proj X : cyl X ⟶ X` the first projection. For an open `V` of `X` and real numbers `c, d`,
`box V c d` is the open set of points `(x, s)` with `x ∈ V` and `c < s < d`; the interval is
cut down to `[0,1]`, so a box with `c < 0` and `1 < d` contains the whole inverse image of `V`
(`preimage_le_box`). `exists_box_le` finds a box `V × (t - δ, t + δ)` inside any open
neighbourhood of a point `(x, t)`.

Fix an injective resolution `J` of the sheaf of locally constant `M`-valued functions on
`cyl X` (`LocallyConstantFunctions.sheaf`). `ExactOn J n z V c d` says that the cocycle `z` of
degree `n + 1` has a primitive on `box V c d`.

- `local_exact`: a cocycle of positive degree has a primitive near every point, since `J` is
  exact in positive degrees (`TopologicalLocalExactness.exact_iff_locally`).
- `exists_lc_extension`: a locally constant function on the overlap of two boxes over the same
  base, both containing the level `t`, extends to the first box by its value at level `t`.
  The overlap meets each fiber in an interval, which is preconnected.
- `glue_succ` and `glue_zero`: given primitives on `box V₁ c₁ d₁` and `box V₂ c₂ d₂` with
  `c₁, c₂ < t < d₁, d₂`, there is an open `V ∋ x` and a primitive on `box V c₁ d₂`. The
  difference `e` of the two primitives is a cocycle on the overlap. In degree at least two,
  `e` is a coboundary on a smaller box around `(x, t)`. The terms of `J` are flasque
  (`CompactSoft.isFlasque_of_injective`), so `IntervalGluing.exists_correction` adjusts the
  first primitive on a shrunken box so that it agrees with the second on the new overlap.
  The two then glue (`IntervalGluing.exists_dsec_eq_of_glue`). In degree one, `e` is the
  augmentation of a locally constant function (`J.isLimitKernelFork`). Subtracting the
  augmentation of its extension from `exists_lc_extension` makes the primitives agree.
- `exists_primitive_preimage`: every cocycle of positive degree over the inverse image of an
  open `U` of `X` has a primitive over the inverse image of some open `V` with `x ∈ V ≤ U`.
  The relation "the cocycle has a primitive on a box whose interval contains `[min s u,
  max s u]`" holds for `u` near `s`, by `local_exact` and `exists_box_le`. It is transitive:
  if `t` lies between `s` and `u` this is `glue`; otherwise one of the two given intervals
  already contains `[min s u, max s u]` (`interval_cases_aux`). Mathlib's
  `PreconnectedSpace.induction₂'` on `[0,1]` then gives the relation for `0` and `1`, that is,
  a primitive on a box containing the inverse image of a neighbourhood of `x`.

This is the local statement behind the classical homotopy invariance of sheaf cohomology
with constant coefficients for the projection `X × [0,1] → X`. The proof uses no separation
or compactness hypothesis on `X`.
