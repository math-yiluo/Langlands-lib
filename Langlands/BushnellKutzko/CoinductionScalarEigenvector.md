# Eigenvectors of a second character in a coinduced scalar extension

Module: `Langlands.BushnellKutzko.CoinductionScalarEigenvector`.

- `sum_out_mem_coindV`: for `K ≤ U`, a finite-index subgroup `D ≤ K` and a function
  `T : K → U → W` with `T(d s) = T(s)` for `d ∈ D` and `T(s, k x) = ρ(k) T(s k, x)` for `k ∈ K`,
  the function `x ↦ ∑ T(c, x)`, summed over chosen representatives `c` of the right cosets
  `D\K`, lies in the coinduction of `ρ` to `U`. Right multiplication by `k` permutes the cosets
  (`Langlands.FiniteRepresentation.Induction.cosetRightMul`).
- `exists_eigenvector_coindOfLe_of_scalar`: let `ρ` be a nonzero finite-dimensional
  representation of `K ≤ U` acting by scalars `θ₂` on a finite-index subgroup `H₂ ≤ K`, with
  trace zero off `H₂`, and let `θ₁` be a character of a subgroup `H₁ ≤ U` that agrees with `θ₂`
  on `H₁ ∩ H₂`. Then the coinduction of `ρ` to `U` contains a nonzero vector on which `H₁` acts
  through `θ₁`.

The proof of the second statement uses the function `f` on `U` given by
`f(h₂ h₁) = θ₂(h₂) θ₁(h₁)` on the product set `H₂ H₁` and by `0` elsewhere. It is well defined
because the characters agree on `H₁ ∩ H₂`. For `w₀` in the space of `ρ`, the vector
`v(x) = ∑_{c ∈ H₂\K} f(c x) ρ(c)⁻¹ w₀` lies in the coinduction by `sum_out_mem_coindV`, and `H₁`
acts on it through `θ₁` because `f(y h₁) = θ₁(h₁) f(y)`. Its value at `1` is `A w₀` with
`A = ∑_c f(c) ρ(c)⁻¹`. Only the coset `H₂` contributes to the trace of `A`, which is therefore
`dim ρ ≠ 0`. So `A ≠ 0`, and some `w₀` gives `v ≠ 0`.

In Bushnell and Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993), proof
of (5.1.14), printed p. 164, this is the step showing that the representation of `U¹(𝔄_m)`
induced from `η_m` contains `θ_M` on `H¹_M`. The source passes through the representation
induced from `θ_m` and Theorem (3.6.1). Here the trace computation replaces the decomposition of
that induced representation into copies of `η_m`.
