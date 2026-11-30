# Rational chart coordinates of a multipliable root group and field extension

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergChartRational`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Let `N` be a Heisenberg normal form of the root group `U` of a multipliable relative root over
a field `k`. Let `e`, `e'` be natural vector coordinates on `V = U/U₂` and `U₂` in which the
cocycle is bilinear, so that `chartEquiv` identifies points of `U` with vector bilinear
coordinates `(x, w)` (module `RootHeisenbergChartGroup`). This module reads the chart
coordinates of rational points of `U` and `U_K`, and the first-order chart coordinates of
tangent vectors, in the coefficient field. It proves that extension of scalars `k ⊆ K` applies
`k → K` to them, and that Galois automorphisms act on the coordinates of `U_K`-points
coefficientwise. These are the coordinate forms of standard compatibilities of rational points
and Lie algebras with field extension. The formulation is internal to the Library.

## Naturality

- `chartEquiv_symm_comp`, `chartEquiv_symm_comp_vec`, `chartEquiv_symm_comp_center`: the chart
  coordinates of `f ≫ g` are the pullbacks along `f` of those of `g`, for a morphism `f` of test
  schemes.

## Rational points of `U`

- `ratVec he he' hb g : Fin d → k`, `ratCenter he he' hb g : Fin m → k`: the chart coordinates of
  a rational point `g` of `U`, read in `k`.
- `eq_of_ratVec_eq_of_ratCenter_eq`: a rational point is determined by them.
- `exists_ratVec_ratCenter`: every pair of vectors over `k` is attained.
- `baseChangePointsEquiv_rationalExtend`, `chartVec_rationalExtend`, `chartCenter_rationalExtend`:
  the chart coordinates of the extension `GaloisPointComparison.rationalExtend k K U g` of `g` to
  `K` are the images under `k → K` of `ratVec g` and `ratCenter g`. Here `chartVec` and
  `chartCenter` are the chart coordinates of rational points of `U_K` (module
  `RootHeisenbergAdaptedModelPoints`).

## The group law in chart coordinates over `K`

- `chartVec_mul`, `chartVec_one`, `chartVec_inv`, `chartCenter_one`: the vector chart coordinates
  of `U_K(K)` are additive.
- `chartCenter_mul_of_chartVec_eq_zero`: on points with vanishing vector coordinates the central
  coordinates are additive.
- `exists_chartVec_chartCenter`: every pair of vectors over `K` is attained.

## Galois semilinearity

- `specCoeffToOver`, `baseChangeCoeffEquiv_eq_comp`: comparison of the two descriptions of
  `U_K(K)`, as rational points of the base change and as `K`-points of `U`
  (`GaloisPointComparison.baseChangeCoeffEquiv`).
- `chartVec_eq_coeff`, `chartCenter_eq_coeff`: chart coordinates through `K`-points of `U`.
- `chartVec_rationalConjugate`, `chartCenter_rationalConjugate`: for `σ ∈ Aut(K/k)`, the chart
  coordinates of the Galois conjugate `rationalConjugate k K U σ g` are the images under `σ` of
  those of `g`.

## First-order chart coordinates

Assume `U` is affine over `Spec k`.

- `chartVec_affineMap`, `chartCenter_affineMap`: chart coordinates of coefficient points are
  natural in the coefficient algebra.
- `lieVec he he' hb X`, `lieCenter he he' hb X`: the `ε`-parts of the chart coordinates of a
  tangent vector `X` of `U`, a point over `k[ε]`, read in `k`.
- `baseChangePointsEquiv_baseChangeMap`: the base change of a tangent vector, as a point of `U`
  over `Spec K[ε]`, is the coefficient extension along `k[ε] → K[ε]`.
- `genericLieVec`, `genericLieCenter`: the same coordinates for tangent vectors of `U_K`, read
  in `K`. `chartVec_affineBaseTest`, `chartCenter_affineBaseTest`: coefficient extension
  `k[ε] → K[ε]` applies `k → K` to the coordinates.
- `genericLieVec_baseChangeMap`, `genericLieCenter_baseChangeMap`: the first-order chart
  coordinates of the base change `GenericLie.baseChangeMap` of a tangent vector are the images
  under `k → K` of its first-order chart coordinates.
