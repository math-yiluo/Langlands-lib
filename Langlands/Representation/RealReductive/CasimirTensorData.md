# The Casimir element of the trace form as a tensor

Let `R` be a linear real reductive group with Lie algebra `𝔤 = R.lieAlgebra`, complexification
`𝔤_ℂ = R.complexLieAlgebra`, trace form `⟨·,·⟩ = R.lieTraceForm` and Cartan decomposition
`𝔤 = 𝔨₀ ⊕ 𝔭` (`R.realKAlgebra`, `R.pSpace`). Fix a basis `Y₁, …, Y_N` of `𝔤` that is
orthonormal for `⟨·,·⟩` and adapted to the Cartan decomposition with signs `sₐ`: `sₐ = 1` and
`Yₐ ∈ 𝔭`, or `sₐ = −1` and `Yₐ ∈ 𝔨₀`. The Library's Casimir element is
`R.casimir Y s = ∑ₐ sₐ (1 ⊗ Yₐ)²` in `U(𝔤_ℂ)`.

This module writes it as the image of the tensor `∑ₐ aₐ ⊗ bₐ ∈ 𝔤_ℂ ⊗_ℂ 𝔤_ℂ` with

- `aₐ = sₐ (1 ⊗ Yₐ)` (`casimirLeft`) and
- `bₐ = 1 ⊗ Yₐ` (`casimirRight`),

and proves the three properties that the Casimir data of the statement
`Langlands.Archimedean.DolbeaultCasimirVanishingStatement` must have, together with the
identification of the operator:

- `casimirOperator_casimirLeft`: for a Lie algebra representation `dπ` of `𝔤_ℂ`,
  `casimirOperator a b dπ = ∑ₐ dπ(aₐ) dπ(bₐ)` equals `dπ` applied to `R.casimir Y s` (by
  `lift_casimir`). Any family `Y` and signs `s` are allowed here.
- `sum_casimirLeft_tmul_comm`: the tensor is symmetric, `∑ₐ aₐ ⊗ bₐ = ∑ₐ bₐ ⊗ aₐ`, since the
  scalar `sₐ` moves across the tensor product.
- `sum_lie_casimirLeft_tmul_eq_zero`: the tensor is `𝔤_ℂ`-invariant,
  `∑ₐ ([x, aₐ] ⊗ bₐ + aₐ ⊗ [x, bₐ]) = 0` for every `x ∈ 𝔤_ℂ`.
- `sum_pairAdjoint_casimirLeft_tmul`: the tensor is `Ad(K)`-invariant,
  `∑ₐ Ad(k) aₐ ⊗ Ad(k) bₐ = ∑ₐ aₐ ⊗ bₐ` for every `k` in the maximal compact subgroup, with
  `Ad` the adjoint action `R.harishChandraPair.ad` of the Harish-Chandra pair of `R`.

These are instances of the standard fact that the Casimir element of an invariant
nondegenerate form is the image of the invariant tensor dual to the form; here they are
checked directly in the orthonormal basis.

## Proofs

**Expansion in the basis.** `one_tmul_eq_sum` writes `1 ⊗ X = ∑ⱼ ⟨Yⱼ, X⟩ (1 ⊗ Yⱼ)` for
`X ∈ 𝔤`: the coordinates of `X` in an orthonormal basis are its inner products with the basis
vectors.

**A cancellation lemma.** `sum_smul_bilin_symm_eq_zero` says that for a complex bilinear map
`B`, vectors `Dᵢ`, scalars `εᵢ` and a matrix `(a_{ji})` with `εᵢ a_{ji} + εⱼ a_{ij} = 0`,

`∑ᵢ εᵢ (B(∑ⱼ a_{ji} Dⱼ, Dᵢ) + B(Dᵢ, ∑ⱼ a_{ji} Dⱼ)) = 0`.

Expanding gives a double sum `S = ∑ᵢ ∑ⱼ εᵢ a_{ji} (B(Dⱼ, Dᵢ) + B(Dᵢ, Dⱼ))`; exchanging `i` and
`j` gives `S` again with coefficient `εⱼ a_{ij}`, so `2S = 0` and `S = 0`.

**`𝔤_ℂ`-invariance.** Both sides are additive in `x`, so it suffices to take `x = z ⊗ X` with
`z ∈ ℂ` and `X ∈ 𝔤` (induction on the tensor product). Then
`[x, 1 ⊗ Yᵢ] = z ⊗ [X, Yᵢ] = ∑ⱼ cⱼᵢ (1 ⊗ Yⱼ)` with `cⱼᵢ = z ⟨Yⱼ, [X, Yᵢ]⟩`, and the `i`-th term of
the sum is `sᵢ (B(∑ⱼ cⱼᵢ eⱼ, eᵢ) + B(eᵢ, ∑ⱼ cⱼᵢ eⱼ))` for `B` the tensor product map and
`eⱼ = 1 ⊗ Yⱼ`. The cancellation lemma applies because
`sᵢ ⟨Yⱼ, [X, Yᵢ]⟩ + sⱼ ⟨Yᵢ, [X, Yⱼ]⟩ = 0`, which is `sign_mul_lieTraceForm_antisymm` (from
`Yₐ† = sₐ Yₐ`, `sₐ² = 1` and the invariance of the trace form).

**`Ad(K)`-invariance.** Put `Dᵢⱼ = ⟨Yᵢ, Ad(k) Yⱼ⟩`, so that `Ad(k)(1 ⊗ Yⱼ) = ∑ᵢ Dᵢⱼ (1 ⊗ Yᵢ)`
(`pairAdjoint_tmul` and the expansion above). Then
`∑ⱼ Ad(k) aⱼ ⊗ Ad(k) bⱼ = ∑ᵢ ∑ₗ (∑ⱼ sⱼ Dᵢⱼ Dₗⱼ) (eᵢ ⊗ eₗ)`, and `sum_sign_mul_adjoint_coeff`
proves `∑ⱼ sⱼ Dᵢⱼ Dₗⱼ = sᵢ δᵢₗ`:

- `Ad(k)` preserves `𝔨₀` and `𝔭` (`maximalCompactAdjoint_mem_realKAlgebra`,
  `InfinitesimalBound.maximalCompactAdjoint_mem_pSpace`) and the two are orthogonal for the trace
  form (`lieTraceForm_eq_zero_of_mem`), so `Dᵢⱼ = 0` unless `sᵢ = sⱼ`; hence
  `sⱼ Dᵢⱼ = sᵢ Dᵢⱼ`;
- `Ad(k)` preserves the trace form (`lieTraceForm_maximalCompactAdjoint`), so
  `Dᵢⱼ = ⟨Yⱼ, Ad(k⁻¹) Yᵢ⟩` and, by Parseval's identity in the orthonormal basis
  (`sum_lieTraceForm_mul`), `∑ⱼ Dᵢⱼ Dₗⱼ = ⟨Ad(k⁻¹) Yᵢ, Ad(k⁻¹) Yₗ⟩ = δᵢₗ`.

So the double sum is `∑ᵢ sᵢ (eᵢ ⊗ eᵢ) = ∑ᵢ aᵢ ⊗ bᵢ`.
