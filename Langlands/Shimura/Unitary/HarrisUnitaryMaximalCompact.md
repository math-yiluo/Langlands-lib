# Maximal compactness of the Harris compact subgroups

This module works in the archimedean matrix model of Harris's unitary
groups (module `Langlands.Shimura.Unitary.HarrisArchimedeanPair`). Write
`M = ∏_{i ∈ I} Mₙ(ℂ)`, `σ = harrisArchimedeanInvolution n I d` for the
involution `X ↦ (J_i X_iᴴ J_i)_i` with `J_i = signatureMatrix n (n - 1)` at
the distinguished index `d` and `J_i = signatureMatrix n n = 1` elsewhere,
`G¹ = HarrisUnitaryGroup n I d` for the norm-one group `{g ∈ Mˣ : g σ(g) = 1}`,
`Gℝ = HarrisRealGroup n I d` for the similitude group, `K_∞ = harrisKInfinity`
for the stabilizer of Harris's homomorphism and `K_c = harrisUnitaryCompact`
for its norm-one part. `M` has the entrywise product topology. The topologies
of `G¹` and `Gℝ` are inherited from `Mˣ` and `Mˣ × ℝˣ`, respectively (so the
multiplier `ν : Gℝ → ℝˣ` is continuous), and their subgroups have the subspace
topology.

## Statements

- `Langlands.Shimura.le_one_of_forall_pow_mul_le`: if `c > 0` and
  `x ^ k * c ≤ C` for all `k : ℕ`, then `x ≤ 1`.

- `Langlands.Shimura.matrix_eq_one_of_posDef_of_pow_mem`: let `P` be a
  positive definite complex `m × m` matrix with `P Q = 1`. If all powers
  `P ^ k` and `Q ^ k` (`k : ℕ`) lie in one compact set of matrices, then
  `P = 1`.

- `harrisUnitaryComponent i : G¹ →* Mₙ(ℂ)`, the matrix at the index `i`, is
  continuous (`continuous_harrisUnitaryComponent`).
  `harrisSignature i` is `J_i`; `harrisSignature_sq`, `star_harrisSignature`:
  `J_i² = 1` and `J_iᴴ = J_i`. `harrisArchimedeanInvolution_apply_apply`:
  `σ(X)_i = J_i X_iᴴ J_i`. `harrisUnitary_inv_apply`: for `g ∈ G¹`,
  `(g⁻¹)_i = J_i g_iᴴ J_i`. `isUnit_harrisUnitaryComponent`: each `g_i` is
  invertible.

- `harrisSignatureElement`, the element `(J_i)_i` of `G¹`, lies in `K_c`
  (`harrisSignatureElement_mem`), and
  `harrisUnitaryComponent_conj_inv_mul`: with `s = (J_i)_i`, the component of
  `s g⁻¹ s g` at `i` is `g_iᴴ g_i`.

- `harrisUnitaryCompact_maximal` and
  `harrisUnitaryCompact_isMaximalCompact`: **`K_c` is a maximal compact
  subgroup of `G¹`** (`Langlands.CompactIwasawa.IsMaximalCompact`): every
  compact subgroup of `G¹` containing `K_c` equals `K_c`.

- `harrisCompactPart`: the subgroup `K_∞ ∩ ker ν` of `Gℝ`, where `ν` is the
  multiplier (`mem_harrisCompactPart_iff`). `continuous_unitaryInclusion`:
  the inclusion `G¹ → Gℝ`, `g ↦ (g, 1)`, is continuous.
  `exists_unitaryInclusion_eq`: an element of multiplier one comes from `G¹`.
  `harrisCompactPart_eq_map`: `K_∞ ∩ ker ν` is the image of `K_c`, hence
  compact (`isCompact_harrisCompactPart`).

- `eq_one_of_pos_of_zpow_mem`: a positive real number whose powers and
  inverse powers all lie in one compact set is `1`.

- `harrisCompactPart_maximal` and `harrisCompactPart_isMaximalCompact`:
  **if every element of `Gℝ` has positive multiplier, then `K_∞ ∩ ker ν` is a
  maximal compact subgroup of `Gℝ`.** For `0 < n`, the positivity hypothesis
  follows from Harris's rank alternative `3 ≤ n ∨ ∃ i : I, i ≠ d` by
  `harrisRealGroup_multiplier_positive` (module
  `Langlands.Shimura.Unitary.HarrisRealMultiplierPositive`). The hypothesis
  `0 < n` is needed there: for `n = 0` the matrix algebra `M` has one element,
  so `(1, -1)` is a similitude of multiplier `-1`.

## Proof

The argument is the standard one behind maximality of `K` in the Cartan
decomposition of a real reductive group, carried out directly without the
decomposition itself; it does not follow a specific source.

`matrix_eq_one_of_posDef_of_pow_mem`. Let `v` be an eigenvector of the
Hermitian matrix `P` from Mathlib's orthonormal eigenbasis
(`Matrix.IsHermitian.eigenvectorBasis`), with eigenvalue `μ > 0`
(`Matrix.PosDef.eigenvalues_pos`). Then `P ^ k v = μ ^ k v` and, since
`Q P = 1`, `Q ^ k v = μ⁻ᵏ v`. Choose a coordinate `a` with `v_a ≠ 0`. The
continuous function `X ↦ |(X v)_a|` is bounded by some `C` on the compact set,
so `μ ^ k |v_a| ≤ C` and `μ⁻ᵏ |v_a| ≤ C` for every `k`. Hence `μ ≤ 1` and
`μ⁻¹ ≤ 1` (`le_one_of_forall_pow_mul_le`, using that the powers of a number
`> 1` are unbounded), so `μ = 1`. All eigenvalues being `1`, the spectral
theorem (`Matrix.IsHermitian.spectral_theorem`) gives `P = U · 1 · Uᴴ = 1`.

`harrisUnitaryCompact_maximal`. Let `L ⊇ K_c` be a compact subgroup of `G¹`
and `g ∈ L`. With `s = (J_i)_i ∈ K_c ⊆ L`, the element `p = s g⁻¹ s g` lies
in `L`, and its component at `i` is `P = g_iᴴ g_i`, because
`(g⁻¹)_i = J_i g_iᴴ J_i` and `J_i² = 1`. The matrix `P` is positive
definite, since `g_i` is invertible (`Matrix.PosDef.conjTranspose_mul_self`).
The powers of `p` and of `p⁻¹` lie in `L`, so the powers of `P` and of its
inverse lie in the compact image of `L` under the continuous component map.
Therefore `g_iᴴ g_i = 1`, so `g_i g_iᴴ = 1` for every `i`, which is
membership in `K_c` (`mem_harrisUnitaryCompact_iff`, module
`Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry`). Compactness of
`K_c` is `isCompact_harrisUnitaryCompact` from the same module.

`harrisCompactPart_maximal`. Let `L ⊇ K_∞ ∩ ker ν` be a compact subgroup of
`Gℝ` and `g ∈ L`. The multiplier `ν(g) > 0` has all its powers and inverse
powers in the compact image of `L` under the continuous multiplier, so
`ν(g) = 1` (`eq_one_of_pos_of_zpow_mem`). Thus `L` lies in the image of `G¹`.
The inclusion `G¹ → Gℝ` is inducing (its composite with the projection to
`Mˣ` is the subtype inclusion), so the preimage `L₁` of `L` in `G¹`, whose
image is `L`, is compact (`Topology.IsInducing.isCompact_iff`). It contains
`K_c`, hence equals `K_c` by the previous statement, and so `L` is contained
in the image of `K_c`, which is `K_∞ ∩ ker ν`.
