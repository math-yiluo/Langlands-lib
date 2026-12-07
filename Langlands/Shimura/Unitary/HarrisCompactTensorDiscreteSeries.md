# The ball discrete series tensored with a compact-place factor

Let `G = HarrisUnitaryGroup n I d` be the norm-one group of `harrisArchimedeanInvolution n I d` on `∏_{i ∈ I} M_n(ℂ)`, with `I` finite. At the distinguished place `d` the involution has signature `(n - 1, 1)`; at every other place it is definite, so `G` is the product of `U(n - 1, 1)` at `d` with the compact groups `U(n)` at the places of `I₀ = {i : I // i ≠ d}`. An irreducible unitary representation of such a product is an external tensor product of irreducible unitary representations of the factors. This module builds one: the ball discrete series `harrisBallDiscreteSeries wt hwt` (module `Langlands.Shimura.Unitary.HarrisBallDiscreteSeries`), which depends only on the coordinate at `d`, tensored with the unitarized highest-weight action `harrisCompactPlaceAction e c` (module `Langlands.Shimura.Unitary.HarrisCompactPlaceAction`), which depends only on the coordinates at the places of `I₀`. The tensor product is realized by `matrixTensorAction` (module `Langlands.Representation.Archimedean.MatrixTensorAction`), and the module collects for it the properties of a discrete series candidate: continuity, unitarity, topological irreducibility, admissibility, a differential with the `(𝔤, K)`-module axioms, the action of placewise scalars, and square-integrable coefficients. Each property is obtained from the general tensor results together with the corresponding property of the two factors.

## Restriction to a set of places

The section variables are `n : ℕ`, a type `I` with decidable equality and `d : I`.

- `harrisUnitaryRestrict p : G →* G`, for a decidable predicate `p` on `I`, keeps the coordinates of `g` at the places satisfying `p` and puts the identity at the other places (`harrisUnitaryRestrict_apply`, which holds by definition). The result lies in `G` because the unitary condition is checked place by place and the identity satisfies it at every place (`AlgebraInvolution.apply_one` for `signatureAdjoint`).
- `harrisUnitaryRestrict_mul_restrict`: `g` is the product of its restriction to `{d}` and its restriction to the places other than `d`.

## The ball discrete series

Here `n = m + 2`, `I : Type` is finite, and `wt : Fin (m + 2) → ℤ` is antitone. Let `π = harrisBallDiscreteSeries wt hwt` and `K = harrisUnitaryCompact (m + 2) I d`.

- `harrisBallDiscreteSeriesLie wt hwt` is the Lie action of `HarrisUnitaryLieAlgebra (m + 2) I` on the `K`-finite vectors of `π` (the subrepresentation `continuousFinite ((π).comp K.subtype)`). It is `ballUnitaryCompactFiniteLieAction` (module `Langlands.Shimura.Unitary.HarrisBallHarishChandraModule`) for the dual Levi model with the bounded section weight used to define `π`.
- `hasDerivAt_harrisBallDiscreteSeries`: along a tangent curve `γ` of `G` with tangent `Y` (`IsHarrisUnitaryTangent γ Y`), the orbit `t ↦ π (γ t) v` of a `K`-finite vector `v` has derivative `harrisBallDiscreteSeriesLie wt hwt Y v` at `0`. This is `hasDerivAt_ballUnitaryPolynomialAction`.
- `isHarrisUnitaryExponentialDifferential_harrisBallDiscreteSeries`: the same along the exponential curves `harrisUnitaryExpCurve`, which are tangent curves by `isHarrisUnitaryTangent_expCurve`.
- `harrisBallDiscreteSeries_eq_one`: if the coordinate of `g` at `d` is the identity, then `π g = 1`. This is `harrisBallDiscreteSeries_scalar` with the scalar `1`.

## The tensor product

Fix `e : I₀ → Fin (m + 2) → ℕ` and `c : I₀ → ℤ`, and write `σ = harrisCompactPlaceAction e c`.

- `harrisCompactPlaceAction_scalar`: if `g i = t i • 1` at every place `i`, for units `t : I → ℂˣ`, then `σ g = (∏_{i ∈ I₀} t i ^ hwTwistPlaceDegree e c i) • 1`. The coordinates of `g` at the places of `I₀` are the scalar matrices `GeneralLinearGroup.scalar (t i)`. `hwTwist_piScalar` (module `Langlands.Representation.GLHighestWeight.PlaceScalar`) computes `hwTwist e c` on them, and conjugation by the basis change of `harrisCompactPlaceAction_apply` fixes a scalar matrix.
- `HarrisCompactTensorSpace wt hwt e` is the Hilbert space `PiLp 2 (fun _ : Fin (hwDim e) => HarrisBallDiscreteSeriesSpace wt hwt)`, that is `ℂ^{hwDim e} ⊗ H_π`.
- `harrisCompactTensorDiscreteSeries wt hwt e c : G →* (H →L[ℂ] H)` is `matrixTensorAction σ π`, sending `g` to `σ g ⊗ π g`. Write `T` for it.
- `harrisCompactTensorLie wt hwt e c` is the Lie action `harrisCompactPlaceLie e c ⊗ 1 + 1 ⊗ harrisBallDiscreteSeriesLie wt hwt` on the `K`-finite vectors of `T`, given by `matrixTensorFiniteLie` (module `Langlands.Representation.Archimedean.MatrixTensorFiniteVectors`).

The properties of `T`:

- `isContinuousRepresentation_harrisCompactTensorDiscreteSeries`: the action map `G × H → H` is jointly continuous (`continuous_matrixTensorAction`, from `continuous_harrisCompactPlaceAction` and `continuous_harrisBallDiscreteSeries`).
- `inner_harrisCompactTensorDiscreteSeries` and `norm_harrisCompactTensorDiscreteSeries`: every `T g` preserves inner products and norms (`inner_matrixTensorAction`, since `σ` takes unitary values and `π` preserves inner products).
- `isTopologicallyIrreducible_harrisCompactTensorDiscreteSeries`: `T` is topologically irreducible. This is `isTopologicallyIrreducible_matrixTensorAction`. The index type `Fin (hwDim e)` is nonempty by `hwDim_pos`, and the values of `σ` span all matrices by `span_range_harrisCompactPlaceAction`. The two factors are realized separately: the restriction of `g` to the places other than `d` acts by `σ g` in the first factor (`harrisCompactPlaceAction_eq_of_coord`) and by `1` in the second (`harrisBallDiscreteSeries_eq_one`); the restriction of `g` to `{d}` acts by `1` in the first factor (`harrisCompactPlaceAction_eq_one`) and by `π g` in the second, because `π g` equals `π` of the product of the two restrictions (`harrisUnitaryRestrict_mul_restrict`).
- `isAdmissible_harrisCompactTensorDiscreteSeries`: `T` is admissible for `K` (`isAdmissible_matrixTensorAction` with `isAdmissible_harrisBallDiscreteSeries`).
- `isHarrisUnitaryExponentialDifferential_harrisCompactTensorDiscreteSeries` and `hasDerivAt_harrisCompactTensorDiscreteSeries`: `harrisCompactTensorLie wt hwt e c` is the derivative of `T` on its `K`-finite vectors along the exponential curves and, more generally, along every tangent curve. These are `isHarrisUnitaryExponentialDifferential_matrixTensorAction` and `hasDerivAt_harrisCompactPlace_matrixTensorFiniteLie` applied to the corresponding statements for `π`.
- `isGKModule_harrisCompactTensorDiscreteSeries`: the `K`-finite vectors of `T`, with `harrisCompactTensorLie wt hwt e c`, satisfy the `(𝔤, K)`-module axioms for the pair `harrisUnitaryStabilizerPair (m + 2) I d`. This is `harrisUnitary_isGKModule_of_exp` (module `Langlands.Shimura.Unitary.HarrisUnitaryExpGK`), applied to the continuity, the norm preservation and the exponential differential above.
- `harrisCompactTensorDiscreteSeries_scalar`: if `g i = t i • 1` at every place `i`, then `g` acts on `H` by the scalar `(∏_{i ∈ I₀} t i ^ hwTwistPlaceDegree e c i) · t d ^ (∑_j wt j)`. This is `matrixTensorAction_scalar` with `harrisCompactPlaceAction_scalar` for the first factor and `harrisBallDiscreteSeries_scalar` for the second.
- `memLp_harrisCompactTensorDiscreteSeries_coeff`: let `G` carry a measurable structure for which it is a Borel space with measurable multiplication and inversion, and let `μ` be a left and right invariant, s-finite measure on `G` that is finite on compact sets. Then every coefficient `g ↦ ⟪x, T g y⟫` lies in `L²(μ)`. This is `memLp_matrixTensorAction_coeff` with `memLp_harrisBallDiscreteSeries_coeff`.
