# Smooth extension across a thin singular set

Module `Langlands.Analysis.GenericSegmentSmoothExtension`.

A real-analysis tool for extending a function smooth off a singular set (for instance a union of
hyperplanes) to a smooth function on an open set, when all its derivatives are locally bounded
and have limits at the "good" singular points. It is the Euclidean argument behind the smooth
extension of Harish-Chandra's invariant integral across the walls of the noncompact imaginary
roots (Wallach 1988, 7.4.10; Bouaziz 1994, 3.3.1), where the derivatives have no jumps across a
wall away from the intersections of walls.

## Setting

`V`, `F` real normed spaces, `Ω ⊆ V` open, `A ⊆ V` open with `Ω ⊆ closure A`, and `S ⊆ V`.

`IsGenericSegment A S y y'`: `y, y' ∈ A`, the set of `t ∈ [0, 1]` with `y + t (y' - y) ∉ A` is
finite, and all these points lie in `S`.

## Main result

`contDiffOn_extendFrom_of_genericSegments`: assume `F` complete,
`Ω ×ˢ Ω ⊆ closure {(y, y') | IsGenericSegment A S y y'}`, `h : V → F` is `C^∞` on `A`,
- for every `k` and `x ∈ Ω` there are `r > 0` and `C` with `‖D^k h z‖ ≤ C` for
  `z ∈ A ∩ ball x r`, and
- for every `k` and `s ∈ S`, `D^k h` has a limit at `s` within `A`.

Then `extendFrom A h` (the function taking at each point the limit of `h` within `A`) is `C^∞`
on `Ω`.

## Proof

1. `hasDerivAt_of_eventually_hasDerivAt_of_ne`: a function of one real variable with derivative
   `g` on a punctured neighbourhood of `x`, with `f` and `g` continuous at `x`, has derivative
   `g x` at `x`.
2. `norm_sub_le_of_isGenericSegment` (mean value inequality along a generic segment): if `φ`
   has continuous derivative `φ'` on `A`, `φ` and `φ'` have limits within `A` at the points of
   `S`, and `‖φ'‖ ≤ C` on the points of the segment in `A`, then
   `‖φ y' - φ y‖ ≤ C ‖y' - y‖`. The restriction of `φ` to the segment, glued at its finitely
   many singular points by the limits, is differentiable everywhere on the segment by step 1.
3. `norm_sub_le_of_genericSegments`: the same Lipschitz bound for all `y, y' ∈ A ∩ B`, `B ⊆ Ω`
   open convex, by density of generic segments and continuity of `φ` on `A`
   (`le_of_mem_closure_of_forall_le`).
4. `exists_tendsto_of_norm_sub_le`, `exists_tendsto_of_genericSegments`: a locally Lipschitz
   function on `A` has a limit within `A` at every point of `Ω` (Cauchy filter in a complete
   space).
5. `hasFDerivAt_extendFrom_of_genericSegments` (the `C¹` step): if `φ` and `φ'` have limits
   within `A` at every point of `Ω` and of `S`, the extension of `φ` has at each `x ∈ Ω` the
   derivative `L`, the extension of `φ'` at `x`: step 3 applied to `z ↦ φ z - L z` on small
   balls, passed to the limit, bounds the remainder.
6. The extensions `x ↦ extendFrom A (D^m h) x` form a Taylor series of `extendFrom A h` on `Ω`
   (`HasFTaylorSeriesUpToOn`): their limits exist at every point of `Ω` by step 4 (the bound on
   `D^{m+1} h` makes `D^m h` locally Lipschitz), step 5 applied to `φ = D^m h` and to the
   curried `D^{m+1} h` gives the derivatives, and the extensions are continuous on `Ω`
   (`continuousOn_extendFrom`). `extendFrom_comp_of_continuous` (the extension commutes with a
   continuous map applied to the values) handles the currying isometries.

## Hyperplane arrangements

Let `V` be finite-dimensional.

- `exists_mem_forall_ne_zero`, `subset_closure_forall_ne_zero`: the points off finitely many
  hyperplanes `ℓ i = 0` (`ℓ i ≠ 0`) are dense in every open set (a hyperplane has Lebesgue
  measure zero).
- `map_add_smul_sub`, `subsingleton_segment_hyperplane`: a segment starting off a hyperplane
  meets it at most once.
- `subset_closure_genericSegments_of_hyperplanes`: let `Ω` be open and convex, let the points of
  `Ω` off finitely many hyperplanes `ℓ i = 0` lie in `A`, the points of `Ω \ A` lie on these
  hyperplanes, and the points of `Ω \ A` outside finitely many codimension-two subspaces
  `f j = g j = 0` (`f j`, `g j` linearly independent) lie in `S`. Then generic segments are
  dense in `Ω × Ω`. Proof: choose the first endpoint off all hyperplanes `ℓ i = 0`, `f j = 0`,
  and the second off these and off the hyperplanes spanned by the first endpoint and each
  subspace `f j = g j = 0`; the segment then meets each `ℓ i = 0` at most once and misses each
  subspace `f j = g j = 0`.

## One wall

`exists_tendsto_of_sides`: near `s`, let `A ∩ ball s r` be the complement of the hyperplane
`ℓ = ℓ s`, and let `φ` have derivative `φ'` with `‖φ'‖ ≤ C` on `A ∩ ball s r`. Then `φ` has a
limit at `s` from each side (step 4 on the two convex half-balls); if, for a direction `T` with
`ℓ T > 0`, any one-sided limits of `t ↦ φ (s + t T)` at `0` agree, the two limits coincide and
`φ` has a limit at `s` within `A`.
