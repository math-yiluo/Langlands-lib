# Integrals of a spherical function over a bi-invariant set

Module `Langlands.BaseChange.SphericalBiInvariantAverage`.

Let `H` be a topological group with a Borel measure `μ`, `K` a compact subgroup
with Haar probability measure `normalizedHaar K`, and `Ξ : H → ℝ` a nonnegative continuous
function satisfying the functional equation

  `∫_K Ξ(a k b) dk = Ξ(a) Ξ(b)` for all `a, b ∈ H`.

For Harish-Chandra's spherical function this is Waldspurger's Lemma II.1.3, proved in the
Library as `integral_rationalXi_mul_mul`
(module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights`). The module shows
that the integral of `Ξ(a y b)` over a set `C` with `K C = C = C K` factors as
`Ξ(a) Ξ(b) ∫_C Ξ`. In the proof of `EllipticSchwartzOrbitalNearbyFinitenessStatement` it is
applied with `a = h`, `b = h⁻¹` to average the orbital integrand `Ξ(h y h⁻¹)` over `y`.

## Results

- `setLIntegral_mul_left_eq_of_forall_mem_iff`: for a left invariant `μ` and a measurable set
  `C` with `k y ∈ C ↔ y ∈ C` for all `y`, `∫_C f(k y) dμ(y) = ∫_C f dμ` (lower Lebesgue
  integrals of `f : H → ℝ≥0∞`).
- `setLIntegral_mul_right_eq_of_forall_mem_iff`: the same for right translation by `k` and a
  right invariant `μ`.
- `setLIntegral_ofReal_mul_mul_eq_left`: if `H` is second countable, `μ` is s-finite and left
  invariant, and `K C = C`, `∫_C Ξ(a y b) dy = Ξ(a) ∫_C Ξ(y b) dy`.
- `setLIntegral_ofReal_mul_eq_right`: under the same hypotheses with `μ` right invariant and
  `C K = C`,
  `∫_C Ξ(y b) dy = Ξ(b) ∫_C Ξ(y) dy`.
- `setLIntegral_ofReal_mul_mul_eq`: for `μ` invariant on both sides and `C` with
  `K C = C = C K`, `∫_C Ξ(a y b) dy = Ξ(a) Ξ(b) ∫_C Ξ(y) dy`.

All integrals are lower Lebesgue integrals of `ENNReal.ofReal ∘ Ξ`, so no integrability
hypothesis is needed.

## Proofs

The translation lemmas rewrite the set integral as an integral of an indicator function over
`H`, apply the invariance of `μ` (`lintegral_mul_left_eq_self`, `lintegral_mul_right_eq_self`),
and compare the indicators using the hypothesis on `C`.

For `setLIntegral_ofReal_mul_mul_eq_left`, the integral over `C` equals its average over
`k ∈ K` (the measure of `K` is `1`); for each `k` the substitution `y ↦ k y`, allowed by
`K C = C`, turns the integrand into `Ξ(a k (y b))`. Tonelli's theorem
(`lintegral_lintegral_swap`, the integrand being continuous on `K × H`) exchanges the two
integrals, and the inner integral over `K` is `Ξ(a) Ξ(y b)` by the functional equation (the real
integral of the continuous function `k ↦ Ξ(a k y b)` on the compact group `K` agrees with its
lower integral since `Ξ ≥ 0`). The right-hand version is the same argument with `y ↦ y k`, and
`setLIntegral_ofReal_mul_mul_eq` combines the two.
