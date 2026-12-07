# Height-weighted smooth vectors for `GL_n(ℝ)` and `GL_n(ℂ)`

The declarations are in `Langlands.NormalizedIntertwining.Archimedean.HeightWeightedSmoothVectors`,
module `Langlands.Representation.NormalizedIntertwining.Archimedean.HeightWeightedSmoothVectors`.

## Setting

`F` is `ℝ` or `ℂ` (an `RCLike` field) and `G = GL_n(F)` is `Langlands.GeneralLinear n F`, a real
Lie group modelled on the matrices `M = Matrix (Fin n) (Fin n) F` (`matrixModel F n`).
`unitHeight g = max 1 (max ‖g‖ ‖g⁻¹‖)`, and `iteratedRightDerivative F Xs W` is the iterated right
derivative of `W` along the list `Xs` of matrices.

`E = C₀(G, ℂ)` is the Banach space of continuous complex functions on `G` vanishing at infinity,
with the supremum norm. For `d = N + 1`, `R = HeightWeightedRightTranslation.representation d`
(module `Langlands.Representation.Archimedean.HeightWeightedRightTranslation`) is the
continuous representation

`(R(g) φ)(x) = (unitHeight (x g) / unitHeight x) ^ d · φ(x g)`,

that is, right translation conjugated by multiplication with `unitHeight ^ d`. Smooth vectors and
Lie derivatives are those of `Langlands.Representation.Archimedean.SmoothVectors`: `φ` is smooth
when the orbit map `g ↦ R(g) φ` is a smooth map `G → E`, and `lieDerivative 𝓘G R X φ` is the
derivative of the orbit map at `1` in the direction `X`.

## Declarations

- `HasHeightDerivativeBound F n N W`: `W : G → ℂ` is smooth and for every word `Xs` there is
  `C ≥ 0` with `‖iteratedRightDerivative F Xs W g‖ ≤ C · unitHeight g ^ N` for all `g`. The
  exponent `N` is the same for all words; the constant may depend on the word.
- `hasHeightDerivativeBound_rightDerivative`: if `W` has this property, so does its right
  derivative `R(X) W` for every matrix `X`, with the same `N`.
- `weightedVector hW`: the function `x ↦ unitHeight x ^ (-(N + 1)) · W x` as an element of
  `C₀(G, ℂ)`; `weightedVector_apply` records its values and `weightedVector_congr` that it depends
  only on `W`.
- `translate_weightedVector_apply`: `(R(g) (weightedVector hW))(x) =
  unitHeight x ^ (-(N + 1)) · W (x g)`; translation in `R` is right translation of `W` followed by
  the same weighting.
- `weightedVector_isSmooth`: `weightedVector hW` is a smooth vector of `R`.
- `lieDerivative_weightedVector`: for every matrix `X`,
  `lieDerivative 𝓘G R X (weightedVector hW) = weightedVector (hasHeightDerivativeBound_rightDerivative hW X)`,
  so the Banach Lie derivatives of the weighted vector are the weighted right derivatives of `W`.

## Proof

Vanishing at infinity: the bound for the empty word gives `|W x| / unitHeight x ^ (N + 1) ≤
C / unitHeight x`, and the sublevel sets of `unitHeight` are compact.

Smoothness is proved in matrix coordinates. The map `A ↦ R(A) (weightedVector hW)` is extended
from `G` to all matrices by sending non-invertible matrices to the identity element; on the open
set of invertible matrices it agrees with the orbit map. For a family `f : M → E` and a continuous
candidate derivative `D : M → (M →L[ℝ] E)` on an open set, if every point evaluation
`A ↦ f(A)(x)` has derivative `(D A)(·)(x)`, then `f` has Fréchet derivative `D` in the supremum
norm: the mean value inequality bounds each evaluation of the remainder uniformly in `x`, since
point evaluations have norm at most `1`.

For the weighted orbit, the evaluation at `x` is `A ↦ unitHeight x ^ (-(N + 1)) · W (x A)`, whose
derivative in the direction `Y` is computed from the derivative of the extension of `W` to the
invertible matrices. Writing `A⁻¹ Y` in the real coordinates `Re A_pq`, `Im A_pq` with dual
directions `E_pq`, `I · E_pq`, this derivative equals the evaluation at `x` of

`D(A) Y = Σ_b coordinate_b (A⁻¹ Y) · R(A) (weightedVector (R(direction_b) W))`,

a finite sum of orbit maps of right derivatives of `W` (which satisfy the same bound) times
smooth scalar functions of `A`. An induction on the order `m` then proves, simultaneously for all
`W` with `HasHeightDerivativeBound F n N W`, that the orbit map is `C^m` on the invertible
matrices; composing with the smooth inclusion `G → M` gives `weightedVector_isSmooth`.

At `A = 1` the formula gives `D(1) X = weightedVector (R(X) W)` after evaluating at each `x` and
using the uniqueness of derivatives, which is `lieDerivative_weightedVector`.

## Origin

The construction generalizes the weighted vectors of the real Whittaker setting in
`Langlands.Global.RankinSelberg.RealWhittakerWeightedVectors` from `GL_{r+1}(ℝ)` to `GL_n(F)` for
`F = ℝ` or `ℂ`. Embedding functions of uniform moderate growth as smooth vectors of a Banach
representation on a weighted space of continuous functions is the standard device of the
Casselman–Wallach theory (Wallach, *Real Reductive Groups II*).
