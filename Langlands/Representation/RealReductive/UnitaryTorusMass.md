# The Haar mass of the centralizer of a regular torus point

Module `Langlands.Representation.RealReductive.UnitaryTorusMass`, namespace
`Langlands.RealReductive`. It builds on
`Langlands.Representation.RealReductive.UnitaryCartan`, whose objects it uses throughout:
the group `G = ∏_{i∈ι} U(p_i, n − p_i)` (`productUnitaryGroup ι n p`), the torus points
`torusPoint θ = diag(e^{iθ})`, the Vandermonde product `vandermonde ι n θ`, the Lie algebra
`centralizerLie` of a centralizer, the trace density `HasTraceDensity` and the orbit measures
`OrbitMeasures`.

## Main result

Let `θ : ι × Fin n → ℝ` be angles with `vandermonde ι n θ ≠ 0`, so that in each factor the
points `e^{iθ(i,k)}` are pairwise distinct. Let `M : OrbitMeasures ι n p μG (torusPoint θ) c`,
so `M.centralizer` is a Haar measure on the centralizer `G_θ` of `torusPoint θ` whose trace
density is `c`: for every basis `b` of `centralizerLie`, the measure of the exponential image
of the box `{X : |b.repr X i| < ε}`, divided by `(2ε)^{dim}`, tends to
`c · √|det (Σ_τ Re tr(b_i,τ b_j,τ))_{ij}|` as `ε → 0⁺`.

- `OrbitMeasures.centralizer_univ_torusPoint`:
  `M.centralizer univ = ENNReal.ofReal (c · (2π)^{|ι|·n})`.
- `OrbitMeasures.toReal_centralizer_univ_torusPoint`: the same identity for
  `(M.centralizer univ).toReal`.
- `OrbitMeasures.density_pos_of_torusPoint`: such orbit measures force `0 < c`.
- `OrbitMeasures.pos_and_centralizer_univ_torusPoint` states both facts together.

This is the elementary normalization of the Haar measure of a compact torus
`T ≅ (ℝ/2πℤ)^N`, `N = |ι|·n`, in which the trace form is minus the standard inner product
of the angle coordinates: Lebesgue measure in the angle coordinates has trace density `1`,
so the measure of density `c` gives `T` the mass `c (2π)^N`. The statement is derived; it is
the computation that converts the centralizer measures of `OrbitMeasures` at a regular
elliptic point into the normalized group integral
`O_t(f) = (c (2π)^N)^{-1} ∫_G f(g⁻¹ t g) dμ_G(g)`.

## The centralizer and its Lie algebra

- `circlePoint_ne_of_vandermonde_ne_zero`: nonzero Vandermonde product makes the circle
  points of each factor distinct; `apply_eq_zero_of_commute_angleMatrices`: a matrix family
  commuting with `angleMatrices θ` is then diagonal.
- `productUnitaryInvolution_apply`, `productUnitaryInvolution_apply_diag`,
  `productUnitaryInvolution_apply_of_ne`: entries of the signature adjoint
  `X_i ↦ J X_i^* J`.
- `circleMatrices z`, `circleUnit z` and the homomorphism `circleTorusHom` from
  `ι × Fin n → Circle` to `G` send `z` to the diagonal matrices with entries `z(i,k)`
  (`circleUnit_mem`, `continuous_circleTorusHom`, `torusPoint_eq_circleTorusHom`).
- `mem_pointCentralizer_iff`: `g` centralizes `δ` iff their matrices commute;
  `circleTorusHom_mem_pointCentralizer`: diagonal circle matrices centralize every torus point;
  `mem_pointCentralizer_torusPoint_iff`: for regular `θ` the centralizer is exactly the range
  of `circleTorusHom` (a commuting unitary is diagonal, and its diagonal entries have norm `1`).
- `torusAngleMap φ = diag(i φ)`, a real-linear injective map
  (`torusAngleMap_injective`) with `exp (torusAngleMap φ) = angleMatrices φ`
  (`exp_torusAngleMap`, using `exp_productMatrices_apply` to compute the exponential factor
  by factor). `mem_centralizerLie_angleMatrices_iff`: for regular `θ`, `centralizerLie` of
  `angleMatrices θ` is the range of `torusAngleMap` (an element is diagonal, and `X + σX = 0`
  forces imaginary diagonal entries). `sum_trace_torusAngleMap`: the trace form satisfies
  `Σ_τ Re tr(diag(iφ)_τ diag(iψ)_τ) = −Σ_r φ_r ψ_r`.

## The angle basis

`torusAngleEquiv` is the resulting linear isomorphism from the angles onto `centralizerLie`,
so the latter has dimension `|ι|·n` (`finrank_centralizerLie_angleMatrices`).
`torusAngleBasis` is the image of the standard basis, indexed by
`Fin (finrank)` through `torusAngleIndex`; its coordinates are the angle coordinates
(`torusAngleBasis_repr`, `torusAngleBasis_apply`), and by `sum_trace_torusAngleMap` its trace
Gram matrix is `−1`, so `abs_det_trace_torusAngleBasis` gives `|det| = 1`.

## Circle coordinates

The standard measure on `AddCircle (2π)` is the Haar measure of total mass `2π` (Mathlib);
the module enables it through the instance `torusMassTwoPiPos : Fact (0 < 2π)`, local to its
last section.

- `torusCoordinates θ x = circleTorusHom (toCircle ∘ x)`, valued in the centralizer, is
  additive-to-multiplicative (`torusCoordinates_add`), continuous and injective; for regular
  `θ` it is surjective, so `torusCoordinatesHomeomorph` is a homeomorphism from the compact
  group `(ℝ/2πℤ)^{ι×Fin n}` onto the centralizer.
- `addCircle_norm_lt_iff`: for `ε ≤ π`, `‖y‖ < ε` iff `y` is the class of some `t` with
  `|t| < ε`. With `angleMatrices_eq_circleMatrices` and `circleMatrices_injective` this gives
  `torusCoordinates_preimage`: the preimage of the exponential box of side `2ε ≤ 2π` is the
  product of the balls of radius `ε`, of volume `(2ε)^{|ι|·n}` (`volume_pi_ball_addCircle`);
  the whole product has volume `(2π)^{|ι|·n}` (`volume_univ_addCircle_pi`).

## Proof of the main result

The push-forward `ν` of the volume of `(ℝ/2πℤ)^{ι×Fin n}` under the circle coordinates is a
finite left-invariant measure on the compact, second countable centralizer (left invariance
from `torusCoordinates_add` and translation invariance of the volume). By uniqueness of Haar
measure (Mathlib's `isMulLeftInvariant_eq_smul`), `ν = s · M.centralizer` for a scalar
`s ≥ 0`, and `s ≠ 0` since `ν` has mass `(2π)^{|ι|·n} > 0`. For `0 < ε ≤ π` the box of the
trace density, taken in `torusAngleBasis`, has `ν`-measure `(2ε)^{|ι|·n}`, so the quotient
in the trace density equals `1/s` for these `ε`. The trace density of `M`, whose Gram factor
is `√1 = 1` for this basis, says that the quotient tends to `c`; hence `c = 1/s > 0`, and
`M.centralizer univ = ν(univ)/s = c (2π)^{|ι|·n}`.
