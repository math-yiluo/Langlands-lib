# The Cayley transform on a nilpotent filtration

The module `Langlands.Algebra.FilteredCayleyTransform` develops the Cayley transform
`x ↦ (1 + x)(1 - x)⁻¹` in a ring `R` that carries a nilpotent filtration, without any
topology. It is the algebraic input for the Haar modulus of a unipotent radical computed
through its Lie algebra in `Langlands.BaseChange.Unitary.SimilitudeRadicalCayley`.

## Definitions

- `IsNilpotentFiltration F m` for `F : ℕ → AddSubgroup R`: the subgroups decrease,
  `F a * F b ⊆ F (a + b)`, and `F m = 0`. Its fields are `antitone`, `mul_mem` and
  `eq_bot`.
- `truncGeomSum m x = ∑_{i ≤ m} x ^ i`, the truncated geometric series.
- `nilCayley m x = 2 · truncGeomSum m x - 1`. For `x ∈ F 1` the series is `(1 - x)⁻¹`,
  so this is `(1 + x)(1 - x)⁻¹ = 2 (1 - x)⁻¹ - 1`.
- `nilCayleyInv m u = 1 - truncGeomSum m ((1 - u) · ⅟2)`, defined when `2` is invertible.
  For `u ∈ 1 + F 1` the series is `(1 - (1 - u)/2)⁻¹ = 2 (1 + u)⁻¹`, so this is
  `(u - 1)(u + 1)⁻¹`.

## Results

In namespace `IsNilpotentFiltration`, for `hF : IsNilpotentFiltration F m`:

- `pow_eq_zero`: every `x ∈ F 1` satisfies `x ^ (m + 1) = 0`. Then `sub_mul_geomSum`
  and `geomSum_mul_sub` say that `truncGeomSum m x` is a two-sided inverse of
  `1 - x`, and `geomSum_eq_of_mul` says that it is the only right inverse.
- `cayley_sub_one_mem` and `cayleyInv_mem` (the latter when `⅟2 ∈ F 0`): the two
  transforms map `F 1` into `1 + F 1` and back. `cayleyInv_cayley` (for `x ∈ F 1`) and
  `cayley_cayleyInv` (for `u ∈ 1 + F 1`, when `⅟2 ∈ F 0`) say that they are inverse
  bijections between `F 1` and `1 + F 1`.
- `cayley_neg_mul_cayley`: `nilCayley m (-x) · nilCayley m x = 1` for `x ∈ F 1`.
- `cayleyInv_sub_cayleyInv_sub_mem` and `sub_mem_of_cayleyInv_sub_mem`: to first
  order along the filtration, the inverse transform is the map `u ↦ (u - 1)/2`. In
  particular two elements of `1 + F 1` agree modulo `F k` exactly when their Cayley
  coordinates do.
- `cayleyInv_mul_sub_mem` (**triangularity**): let `h ∈ 1 + F 1`, and let the Cayley
  coordinates of `u, v ∈ 1 + F 1` agree modulo `F k`. Then left multiplication by `h`
  changes the two coordinates by amounts that agree modulo `F (k + 1)`.
- `map_nilCayleyInv` and `map_nilCayley`: ring endomorphisms commute with both
  transforms. By `antiMap_nilCayley`, an additive map `σ` with `σ 1 = 1` and
  `σ (x y) = σ y σ x` commutes with `nilCayley`.
- `mul_antiMap_eq_one_iff` (**unitarity**): let `σ` be such an anti-endomorphism that
  preserves `F 1`, and let `u ∈ 1 + F 1`. Then `u σ(u) = 1` exactly when the Cayley
  coordinate `x` of `u` satisfies `σ x = -x`.

## Proofs

Everything follows from the nilpotence `x ^ (m + 1) = 0` on `F 1`. This nilpotence
comes from `F a * F b ⊆ F (a + b)` and `F m = 0`. The two inverses are rewritten as
products of `truncGeomSum` with linear factors, and `noncomm_ring` closes the
identities. Triangularity uses the identity
`(1 - p)⁻¹ - (1 - q)⁻¹ = (1 - p)⁻¹ (p - q)(1 - q)⁻¹` (`geomSum_sub_geomSum`), which puts
the difference of two inverses one filtration step deeper than the difference of their
arguments. Unitarity combines `antiMap_nilCayley` with `cayley_neg_mul_cayley`:
`σ u = nilCayley m (σ x)`, and `u⁻¹ = nilCayley m (-x)`.

## Provenance

The Cayley transform `X ↦ (1 + X)(1 - X)⁻¹`, which carries skew-adjoint matrices to
unitary ones, goes back to Cayley (1846). On nilpotent elements the transform and its
inverse are polynomial, and this module uses only that case.
