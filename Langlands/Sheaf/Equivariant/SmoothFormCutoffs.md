# Invariant cutoffs from free slices

The module `Langlands.Sheaf.Equivariant.SmoothFormCutoffs` constructs the invariant smooth
cutoff functions `SmoothFormSoftness.HasInvariantCutoffs` for a group action with free slices
in the sense of `SmoothFormExactness.HasFreeSlices`. It concludes that the sheaves of descended
smooth forms `SmoothFormComplex.formSheaf` of such an action are `c`-soft. All declarations are
in the namespace `Langlands.Sheaf.Equivariant.SmoothFormCutoffs`.

The module imports `Langlands.Sheaf.Equivariant.SmoothFormExactness` (the action labels
`actInv`, `actCoeff`, `actRT`, `actRel`, the structures `IsSmoothAction` and `IsFreeSlice`, and
`HasFreeSlices`) and `Langlands.Sheaf.Equivariant.SmoothFormSoftness` (`IsSmoothFun`,
`HasInvariantCutoffs`, `isCSoft_formSheaf`). From Mathlib it uses `ContDiffBump` and
`Real.smoothTransition`.

## Smooth functions on the cover

Here `s` is a subset of a real normed space `E` and `T` is a topological space.
`IsSmoothFun χ` (from `SmoothFormSoftness`) says that near every point the function
`χ : s × T → ℝ` is a `C^∞` function of the first coordinate on a product neighbourhood.

- `isSmoothFun_of_locally hs`: for open `s`, it is enough that every point has an open
  neighbourhood `O` in `s × T` and an open set `V ∋ z` of `E` such that `χ` agrees on
  `O ∩ (V × T)` with a function `α`, `C^∞` on `V`, of the first coordinate. A product
  neighbourhood inside `O` is supplied by `SmoothFormDescent.exists_box`.
- `isSmoothFun_const`, `IsSmoothFun.add`, `isSmoothFun_sum` (finite sums) and
  `IsSmoothFun.comp` (composition with a `C^∞` function `ℝ → ℝ`): `IsSmoothFun` is preserved
  by these operations.

## Setting

A group `Γ` acts on `T` with continuous translations and on `s` through `act` with
`hact : IsSmoothAction s act`. A representation `ρ : Γ →* (F →L[ℂ] F)` gives the
coefficients. The set `s` is open (`hs`), and `p : s × T ⟶ Y` is a continuous map to a
topological space. The hypothesis `hr` says that every pair related by `actRel act γ` lies in
one fibre of `p`. The hypothesis `horb` is the converse: two points with the same image under
`p` are related by some `γ`. So the fibres of `p` are exactly the orbits.

## Functions on a free slice

Let `IsFreeSlice act ρ O B S` hold for an open set `O ⊆ s × T`, an open convex `B ⊆ s` and an
open `S ⊆ T`.

- `sliceFun p B S α : Y → ℝ` is defined for `α : E → ℝ`. At a point `y = p x` with `x` in
  `B × S` its value is `α` of the first coordinate of (a chosen such) `x`. At other points of
  `Y` it is `0`.
- `sliceFun_apply`: `sliceFun p B S α (p x) = α x.1` for every `x` in `B × S`, so the value
  does not depend on the choice. Two points of `B × S` over the same point of `Y` are related by
  some `γ` (by `horb`). By the `free` field of `IsFreeSlice`, `act γ` is the identity on `B`, so
  the two points have the same first coordinate.
- `sliceFun_eq_zero`, `sliceFun_nonneg`: `sliceFun` is `0` at `y` if `α` vanishes at the first
  coordinates of all points of `B × S` over `y`, and it is nonnegative if `α` is.
- `sliceFun_eq_zero_of_notMem`: if the support of `α` is contained in `D` and `t ∈ S`, then
  `sliceFun` vanishes off the image under `p` of `D × {t}`. A point `x` of `B × S` is related to
  `(x.1, t)` by the `vertical` field of `IsFreeSlice`, so it lies over the same point as `(x.1, t)`.
- `isSmoothFun_sliceFun`: if `Y` is Hausdorff, `α` is `C^∞`, `D ⊆ B` contains the support of
  `α`, `t ∈ S` and the image `C` of `D × {t}` in `Y` is compact, then `sliceFun p B S α ∘ p`
  satisfies `IsSmoothFun`. A point `x` over `C` is related by `horb` to a point of `D × {t}`,
  so it lies in `O` by the `mem` field, and by `cover` it is of the form `γ • σ` with
  `σ ∈ B × S`. On the open set of points `x'` with
  `γ⁻¹ • x' ∈ B × S` the function is `α ∘ act γ⁻¹` of the first coordinate, by
  `sliceFun_apply` and `hr`. Off `C`, the set `p⁻¹ (Y \ C)` is open because `C` is compact in a
  Hausdorff space, and the function vanishes there.

## Bumps and cutoffs

- `exists_bump`: let `E` be finite-dimensional, `Y` Hausdorff, `p` open and surjective, and
  let `HasFreeSlices act ρ p` hold. For every point `y` of an open set `V` of `Y` there are a
  function `β : Y → ℝ`, an open `N ∋ y` and a compact `C ⊆ V` such that `β ∘ p` satisfies
  `IsSmoothFun`, `β ≥ 0`, `β = 1` on `N` and `β = 0` off `C`. Proof: choose a neighbourhood
  `W ⊆ V` of `y` with a free slice `B × S` and write `y = p (γ₀ • σ)` with `σ ∈ B × S`. Take a
  ball of radius `r` around `σ.1` inside `B` and the `ContDiffBump` `f` with radii `r / 4` and
  `r / 2` at `σ.1`. Set `β = sliceFun p B S f`, `N = p (ball(σ.1, r / 4) × S)` (open because `p`
  is open) and `C = p (closedBall(σ.1, r / 2) × {σ.2})`. The set `C` is compact because closed
  balls of a finite-dimensional space are compact, and it lies in `W` by the `mem` field of
  `IsFreeSlice`.
- `hasInvariantCutoffs`: under the same hypotheses,
  `SmoothFormSoftness.HasInvariantCutoffs p (actInv act) (actRT Γ T)` holds. For a compact `K`
  inside an open `U`, cover `K` by finitely many of the open sets `N` of bumps `β_i` with
  compact sets `C_i ⊆ U`. Let `Φ = ∑ β_i` and `χ = smoothTransition ∘ Φ ∘ p`. Then `χ` is
  smooth on the cover. It is constant on fibres of `p` and hence along labelled pairs (`hr`).
  Also `χ = 1` over the union of the sets `N` (where `Φ ≥ 1`), and `χ = 0` off the compact union
  of the sets `C_i` (where `Φ = 0`).
- `isCSoft_formSheaf_of_hasFreeSlices`: for a complex normed space `F` that is also a real
  normed space with `IsScalarTower ℝ ℂ F`, and under the same hypotheses, every sheaf
  `SmoothFormComplex.formSheaf hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr q` is `c`-soft
  (`Langlands.Sheaf.CompactSoft.IsCSoft`). This is `SmoothFormSoftness.isCSoft_formSheaf`
  applied to `hasInvariantCutoffs`.

## Provenance

The module is an internal construction, a derived analogue of the construction of smooth
partitions of unity from bump functions in charts, carried out on a quotient of `s × T`. Two
points of a free slice `B × S` over the same point of `Y` have the same first coordinate: by
`horb` they are related by an element, which fixes `B` pointwise by the `free` field. A scalar function of that coordinate
therefore descends to the image of the slice in `Y`. The action may still move the transverse
coordinate within `S`, so the box `B × S` itself need not map injectively to `Y`. The vertical
condition identifies all representatives in each transverse fibre. So for nonempty `S`, and
with fibres equal to orbits (`horb`), the coordinate in `B` parametrizes the image of the slice
bijectively; this image is open when `p` is open.

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, VII.2.2 (printed pp. 139–140), use the de Rham theorem with local
coefficients on a free quotient and a partition of unity to show that the sheaves of forms are
fine. This module constructs the corresponding compactly supported invariant cutoffs for the
product action under `HasFreeSlices`, and does not construct free slices for a particular
action: they are a hypothesis.

## Checks

`lean_check` compiles the module without errors or warnings, and
`isCSoft_formSheaf_of_hasFreeSlices` uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
