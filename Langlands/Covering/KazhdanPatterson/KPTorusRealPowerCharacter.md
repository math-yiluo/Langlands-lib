# Block real-power characters on lifted diagonal elements

Module `Langlands.Covering.KazhdanPatterson.KPTorusRealPowerCharacter`.

## Results

- **`coe_coveredLeviBlockRealPowerCharacter_of_diagonal`**. Let `B` be a block shape of `r`,
  `σ` a central two-cocycle on `GL_r(F)` with values in `μ_n(F)`, and `x` an element of the
  covered Levi `leviPreimage B σ` whose image in `GL_r(F)` is the diagonal matrix with entries
  `d₁, …, d_r`. Then the block real-power character
  `coveredLeviBlockRealPowerCharacter B σ α` (the character `m ↦ ∏ᵢ |det mᵢ|^{αᵢ}`) takes at `x`
  the value `∏ₖ |dₖ|^{α(i(k))}`, where `i(k)` is the block containing the coordinate `k`
  (`Geometric.blockIndex`).
  *Proof.* By `coe_coveredLeviBlockRealPowerCharacter` the value is
  `∏ᵢ |det (q x)ᵢ|^{αᵢ}`, where `q` is `coveredLeviBlockProjection`. The `i`-th block of `q x` is
  the diagonal matrix of the entries in block `i` (`leviEmbedding_apply_same`), so its determinant
  is their product (`Matrix.det_diagonal`). Regroup the product over coordinates by blocks
  through `B.indexEquiv` and use `Real.finsetProd_rpow`.
- **`sum_sq_sub_sum_mul_perm`**: `∑ cₖ² − ∑ cₖ c_{π k} = ½ ∑ (cₖ − c_{π k})²` for real `c` and
  a permutation `π`.
- **`sum_mul_perm_lt_sum_sq`**: if `π` moves some value of `c`, then `∑ cₖ c_{π k} < ∑ cₖ²`.
- **`reversePermutation_isMinimalRepresentative_reverse`**: the block-reversal permutation
  `w_B = B.reversePermutation` is a minimal representative (`Geometric.IsMinimalRepresentative`)
  from the reversed shape `B.reverse` to `B`: it is increasing on every block of `B.reverse`, and
  its inverse is increasing on every block of `B` (`reversePermutation_index`,
  `reversePermutation_symm_index`, `Geometric.index_strictMono`).
- **`eq_reversePermutation_of_mul_inv_mem_blockWeyl`**: a minimal representative `π` from
  `B.reverse` to `B` with `w_B π⁻¹ ∈ W_B` (the block Weyl group `Geometric.blockWeyl B`) equals
  `w_B`. *Proof.* The permutation matrix of `π w_B⁻¹ ∈ W_B` lies in the standard parabolic of
  `B` (`Geometric.permutation_mem_parabolic_of_mem_blockWeyl`). Hence `π⁻¹` and `w_B⁻¹` define
  the same double coset `P_{B.reverse} \ GL_r / P_B`. The Bruhat decomposition
  (`AllField.Geometric.padicParabolicBruhat`, applied over `ℚ`) says the minimal
  representatives index these double cosets injectively.

## Use

These facts feed the generic computation in `KPOppositeGenericCore`. The first gives the
eigenvalues of a central element on the terms of the geometric-lemma filtration. The second and
third give the exponent comparison computed there (`blockExponent_sum_sub_ne_zero`). Put
`c_k = a_{i(k)}` for the block exponents `a`, let `π` be a minimal representative and
`θ = w_B π⁻¹`. The central element `z` used there is the `n`-th power of a lift of a block
scalar matrix, where `μ_n(F)` is the coefficient group of the cocycle; the `n`-th power makes it
central, since `ξ^n = 1` for every `ξ ∈ μ_n(F)`. The projection of `z` to `GL_r(F)` is
diagonal with entries `ϖ^{n c_k}`. Put
`M_π = n (∑ₖ c_k² − ∑ₖ c_k c_{θ⁻¹ k}) = (n/2) ∑ₖ (c_k − c_{θ⁻¹ k})²`. By the first result, the
twist factor at `z`, that is the value of the block real-power character with exponents `s a`,
divided by the twist factor at the conjugate of `z` attached to `π`, is `|ϖ|^{s M_π}`. The number `M_π` is positive when `θ ∉ W_B` (`sum_mul_perm_lt_sum_sq`),
so it is nonzero for every minimal representative other than `w_B`, and the ratio
`|ϖ|^{s M_π}` is then a nonconstant function of `s`. The last two facts identify the term of
the open cell as the one attached to `w_B`.

This explicit calculation is the form, for the one-parameter family `s ↦ s a`, of the generic
separation of central characters of associated Levi subgroups in Bernstein–Deligne–Kazhdan,
*Trace Paley–Wiener theorem for reductive p-adic groups* (J. Analyse Math. 47, 1986),
Lemma 5.4(iii) and its proof. Kaplan–Lapid–Zou (Represent. Theory 27, 2023), proof of
Proposition 5.2(5), invoke that lemma for covers of `GL_r`.
