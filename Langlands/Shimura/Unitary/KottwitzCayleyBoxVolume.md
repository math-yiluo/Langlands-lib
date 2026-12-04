# Cayley boxes for tangent bases related by a determinant one matrix

`KottwitzOrbitalCentralizer` normalizes a Haar measure on the centralizer of
a point `x` over `ℚ_p` by the volumes of Cayley boxes. For a basis `b` of the
tangent space of the centralizer and a level `m`, `cayleyBox` is the set of
Cayley points of the vectors `∑ i, p^m a_i • b i` with integral `a_i`. This
module proves that the normalization does not change when `b` is replaced by
`b P` for a matrix `P` of determinant one. This holds for all sufficiently
high levels and needs the centralizer subalgebra of `x` to be commutative.

**Main theorem** (`exists_measure_cayleyBox_eq_of_det_eq_one`). Let `A` be
finite-dimensional over `ℚ`, and let `x` be a
point of the similitude group over `ℚ_p` (`BaseField p`) whose centralizer
subalgebra in `ℚ_p ⊗[ℚ] A` is commutative. Let `b` be a basis of the tangent
space of its ordinary centralizer (`IsCentralizerTangentBasis`), and let `P`
be a `d × d` matrix over `ℚ_p` with `det P = 1`. Then for every left invariant
measure `μ` on the centralizer there is `m₀` such that for all `m ≥ m₀`,

`μ(cayleyBox (j ↦ ∑ i, P i j • b i) m) = μ(cayleyBox b m)`.

## Generic lemmas

- `chartImage_comp`: the chart image of a relation precomposed with `f` is
  the chart image of the image set under `f`.
- `sum_smul_sum_smul`: `∑ j, c j • ∑ i, P i j • b i = ∑ i, (P c)_i • b i`.
- `finite_quotient_of_isCompact_of_isOpen`: a compact subgroup of a
  topological additive group has finitely many cosets of an open subgroup.
- `isClosed_chartImage_cayley`: let `A` be finite-dimensional over `ℚ`, and
  let `S` be a Hausdorff topological field with a `ℚ`-algebra structure. If
  every coordinate vector of a compact set `Y` has a Cayley point, then the set
  of Cayley points of the vectors `∑ i, a i • b i` with `a ∈ Y` is closed in
  the centralizer. It is the projection of the closed set of pairs `(a, g)` in
  `Y × G` that satisfy the Cayley equations
  `g₁ (1 - t) = s (1 + t)` and `g₂ = s²`. Projection along a compact factor is
  a closed map (`isClosedMap_snd_of_compactSpace`). The unit condition of
  `IsCayleyPoint` holds automatically on this set, because `1 - t` is a unit
  as soon as `a` has some Cayley point.

## Facts about `ℚ_p`

`BaseField p` is the completion of `ℚ` at `p`, with its normed field
structure.

- `baseField_locallyCompactSpace` and `baseField_properSpace` (a local
  instance in this module). The second applies
  `ProperSpace.of_locallyCompactSpace` with the nontrivially normed field
  structure of the valued field.
- `baseField_norm_le_one_iff`: `‖y‖ ≤ 1` exactly when `y` is integral.
- `baseField_natCast_ne_zero`, `baseField_norm_natCast_lt_one`,
  `baseField_norm_natCast_pos`: `0 < ‖p‖ < 1`.
- `exists_eq_pow_mul_iff`: a coordinate vector is `p^m` times an integral
  vector exactly when its sup norm is at most `‖p‖^m`.
- `cayleyBox_eq_chartImage`: the Cayley box of level `m` is the chart image of
  the closed ball of radius `‖p‖^m`.
- `measurableSet_chartImage_cayley`: the chart image of a closed ball on which
  all coordinate vectors have Cayley points is closed, hence measurable. Closed
  balls of `ℚ_p^d` are compact.
- `card_quotient_eq_of_det_eq_one`: let `X₂ = T(X₁)` for a linear automorphism
  `T` of `ℚ_p^d` with `det T = 1`, with `X₁` compact, and let `Y` be a compact
  open subgroup of both. Then `[X₁ : Y] = [X₂ : Y]`. An additive Haar measure
  `ν` is invariant under `T` (`map_linearEquiv_addHaar`), so
  `ν(X₁) = ν(X₂)`, and `ν(Xᵢ) = [Xᵢ : Y] ν(Y)` with `0 < ν(Y) < ∞`.
- `exists_isUltrametricGroupChart_cayley_base`: the chart of
  `exists_isUltrametricGroupChart_cayley` for a tangent basis over `ℚ_p`, with
  `A` finite-dimensional over `ℚ`.

## Proof of the main theorem

Let `r` be the radius of the Cayley chart of `b`, `q = ‖p‖`, and `T` the
linear automorphism `c ↦ P c` of `ℚ_p^d`. Let `C₁` and `C₂` bound the operator
norms of `T` and `T⁻¹`. Choose `m₀` with `(C₁ + 1) q^{m₀} ≤ r` and `k` with
`C₂ q^k ≤ 1`. For `m ≥ m₀` let

- `X₁` be the closed ball of radius `q^m`,
- `X₂ = T(X₁)`, and
- `Y` be the closed ball of radius `q^{m+k}`.

All three lie in the chart ball, and `Y` is contained in both `X₁` and `X₂`.
By `cayleyBox_eq_chartImage` and `sum_smul_sum_smul`, the box of `b` is the
chart image of `X₁` and the box of `b P` is the chart image of `X₂`.
`IsUltrametricGroupChart.measure_chartImage` gives
`μ(image Xᵢ) = [Xᵢ : Y] μ(image Y)`, and the indices agree by
`card_quotient_eq_of_det_eq_one`.

## Instances

The nontrivially normed field structure of `ℚ_p` is used only inside proofs,
through `let`. The statements use the normed field structure of the
completion, so the topology in the statements is the standard one.
