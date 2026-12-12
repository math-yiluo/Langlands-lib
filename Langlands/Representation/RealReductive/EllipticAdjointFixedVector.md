# At an elliptic regular element of `K`, `Ad(k)` fixes no non-zero vector of `𝔭`

Module: `Langlands.Representation.RealReductive.EllipticAdjointFixedVector`, namespace
`Langlands.RealReductive.RealReductiveGroup`.

For a real reductive group `R : RealReductiveGroup 𝔸 G` with Cartan decomposition
`𝔤 = 𝔨 ⊕ 𝔭`, an element `k ∈ K` is elliptic regular (`R.IsEllipticRegular`) when it is regular
and its centralizer in `⁰G` is compact. This module proves that `Ad(k)` then has no non-zero
fixed vector in `𝔭`, when `⁰G = G`. Equivalently `det(1 − Ad(k) | 𝔭) ≠ 0`, which is how the
fact enters the Euler–Poincaré orbital integrals. In Clozel–Labesse (2011), proof of Lemma 3.2,
p. 111, the Euler–Poincaré density on the elliptic regular set is `tr F(k)` times a non-zero
determinant.

## Declarations

- `cartan_symm_exp_smul hΦ X t`: for a homeomorphism `Φ : K × 𝔭 ≃ₜ G` whose underlying map is
  the Cartan map `(k, Y) ↦ k exp(Y)` (`hΦ`), the Cartan coordinates of `exp(t X)`, `X ∈ 𝔭`,
  are `(1, t X)`.
- `eq_zero_of_maximalCompactAdjoint_eq_self hG k hk hX hkX`: if `⁰G = G` (`hG`), `k ∈ K` is
  elliptic regular (`hk`), `X ∈ 𝔭` (`hX`) and `Ad(k) X = X` (`hkX`, with
  `R.maximalCompactAdjoint k`), then `X = 0`.

## Proof

Suppose `X ≠ 0`. By the Cartan decomposition (`cartanDecomposition`) there is a homeomorphism
`Φ : K × 𝔭 ≃ₜ G` given by the Cartan map. Let `ℓ₀ = ⟨X, ·⟩` be the linear form of the trace
form `involutionTraceForm R.dagger` at `X`, continuous on the finite-dimensional `𝔸`, and let
`F(g) = ℓ₀(𝔭-coordinate of Φ⁻¹(g))`, a continuous function on `G`.

The centralizer of `k` in `⁰G = G` is compact, so `F` is bounded above on it, by `M` say. Since
`Ad(k) X = X`, `k exp(t X) k⁻¹ = exp(t Ad(k) X) = exp(t X)` (`exp_adjoint_eq`), so every
`exp(t X)` lies in that centralizer. By `cartan_symm_exp_smul`, `F(exp(t X)) = t ⟨X, X⟩`, and
`⟨X, X⟩ > 0` because the trace form is positive definite for the positive involution `†`
(`involutionTraceForm_self_pos`). For `t = (M + 1)/⟨X, X⟩` this gives `M + 1 ≤ M`, a
contradiction.
