# The unramified principal series along the lower root of `GL₂`

The module `Langlands.Representation.Unramified.RankOneSphericalSection` works over a
p-adic field `F` with its canonical topological data, in the unramified principal series
`principalSeriesOfTuple F z` of `GL₂(F)` for a pair `z = (z₀, z₁)` of nonzero complex
numbers. Its values lie in the tensor product of the two inducing lines.

- `lowerRootPoint F x` is the matrix `[[1, 0], [x, 1]]` of the lower root subgroup.
- `eval_lowerRootPoint`: for a vector `φ` fixed by the spherical subgroup `GL₂(𝒪)`,
  `φ(lowerRootPoint F x) = k(x) · φ(1)`. Here `k = rankOneSphericalKernel` (module
  `RankOneSphericalIntegral`) for the ratio `z₀ / z₁`: `k(x) = 1` on the integer ring and
  `k(x) = q^{ord x} (z₀ / z₁)^{-ord x}` when `ord x < 0`, where `q` is the residue
  cardinality.
- `integral_eval_lowerRootPoint`: let `ℓ` be a complex linear functional on the value
  space, `μ` an additive Haar measure on `F` and `‖z₀ / z₁‖ < 1`. Then
  `x ↦ ℓ(φ(lowerRootPoint F x))` is `μ`-integrable, and its integral is
  `μ(𝒪) · (1 − q⁻¹ z₀/z₁) / (1 − z₀/z₁) · ℓ(φ(1))`.

## Proof

On the integer ring the lower root point lies in `GL₂(𝒪)`, so the value is `φ(1)`. For
`x` outside the integer ring,

```
[[1, 0], [x, 1]] = [[x⁻¹, 1], [0, x]] · [[0, −1], [1, x⁻¹]].
```

The right factor has integral entries and determinant one, so it lies in `GL₂(𝒪)`. The
left factor is upper triangular with diagonal `(x⁻¹, x)`. The normalized covariance of the
induced representation evaluates `φ` there as `δ^{1/2} · z₀^{ord x⁻¹} z₁^{ord x} · φ(1)`.
The square root of the modulus is `(|x⁻¹| / |x|)^{1/2} = |x|⁻¹ = q^{ord x}`, and the
character value is `(z₀ / z₁)^{-ord x}`. This gives `eval_lowerRootPoint`. The integral
statement then follows from `integral_rankOneSphericalKernel`.

## Source

Since `[[1, 0], [x, 1]] = w⁻¹ [[1, −x], [0, 1]] w` for `w = [[0, −1], [1, 0]] ∈ GL₂(𝒪)`,
the integral is the value at `1` of the rank-one intertwining integral of the spherical
vector. The factor `(1 − q⁻¹ z₀/z₁) / (1 − z₀/z₁)` is the ratio of the unramified
factors `L(0, ·)/L(1, ·)` for the character ratio. It is the rank-one case of the fact
used by Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §III.1, p. 650 (PDF
p. 47; `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). There, at the places
where all data are unramified, the normalized intertwining operators act trivially on the
spherical vectors. Only the operators at the finitely many remaining places matter. The
module proves only the rank-one computation stated above.
