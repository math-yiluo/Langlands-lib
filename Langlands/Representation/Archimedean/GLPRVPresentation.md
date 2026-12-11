# The presentation of `Q(ξ)` over `U(𝔫⁺)`

`Langlands/Representation/Archimedean/GLPRVPresentation.lean` proves `exists_upEquivariant`.
Let `A` satisfy `IsLowestCyclic ξ k a` with `a ≠ 0`, and let `c` be a vector of a module `C`
with `E_{i,i+1}^{k_i+1} c = 0`. Then there is a `ℂ`-linear map `L : A → C` with `L a = c` that
commutes with the strictly upper triangular matrix units.

## Results

- `vermaLift`: for a lowest weight vector `x` of weight `μ` in a module `X`, the module map
  `M⁻(μ) → X` with `gen ↦ x`.
- `quotToA`, `quotToA_bijective`: `Q(ξ) ≅ A`, `qgen ↦ a`. Injectivity follows from
  `IsLowestCyclic.mem_of_ne_bot` applied to the kernel.
- `upToVerma_bijective`: `r ↦ r · gen` is a linear bijection from the image of `U(𝔫⁺)` onto
  `M⁻(ξ)`, by `incUp_eq_zero_of_smul_gen` and `lowest_smul_mem_span`.
- `exists_upEquivariant`.

## Proof

Define `M⁻(ξ) → C` by `r · gen ↦ r · c` for `r` in the image of `U(𝔫⁺)`. By
`mem_singularSub_iff`, the singular part consists of sums `Σ y_i s_i` with `y_i ∈ U(𝔫⁺)`, and
these are sent to `Σ y_i E_{i,i+1}^{k_i+1} c = 0`. The map therefore factors through
`Q(ξ) ≅ A`. It commutes with the `E_pq`, `p < q`, because left multiplication by `E_pq`
preserves the image of `U(𝔫⁺)`.
