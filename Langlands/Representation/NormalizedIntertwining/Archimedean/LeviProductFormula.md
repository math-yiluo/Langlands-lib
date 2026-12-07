# The Levi product transform on sums of block products

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviProductFormula`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field), `B` a block shape of `N` with blocks of sizes `N_i`,
`M = ∏_i GL_{N_i}(F)` the block Levi (`B.Levi F`), embedded block diagonally in `GL_N(F)` by
`B.leviEmbedding F`, and `blockLieEmbedding B l Y` the `N × N` matrix with diagonal block `l` equal
to `Y` and all other entries zero. For block words `E i` (lists of `N_i × N_i` matrices),
`leviWord B E` is their concatenation in the order of the blocks, each letter embedded by
`blockLieEmbedding`. `R(Xs)` denotes the iterated right derivative `iteratedRightDerivative F Xs`.

Throughout, `h` is a smooth function on `GL_N(F)`, `T` a finite type, `a_t ∈ ℂ` coefficients and
`w_{t,i}` (`t ∈ T`) smooth functions on `GL_{N_i}(F)` with

`h(m) = ∑_t a_t ∏_i w_{t,i}(m_i)` for all `m ∈ M` (hypothesis `hprod`).

## Main statements

- `prod_mul_mulSingle`, `prod_update_apply`, `contMDiff_update`: bookkeeping for products of
  functions of the blocks when one coordinate is multiplied or one factor is replaced.
- `rightDerivative_blockLieEmbedding_leviEmbedding hh w hw hprod l Y m`: the right derivative along
  the block direction `blockLieEmbedding B l Y` acts on the `l`-th factor:
  `R(Y_l) h(m) = ∑_t a_t (∏_{i ≠ l} w_{t,i}(m_i)) · (R(Y) w_{t,l})(m_l)`.
- `iteratedRightDerivative_blockWord_leviEmbedding hh w hw hprod l E m`: the same for a word `E` of
  block `l`, with `R(E) w_{t,l}` in place of `w_{t,l}`.
- `iteratedRightDerivative_leviWord_leviEmbedding hh w hw hprod E m`: for block words `E i`,
  `R(leviWord B E) h(m) = ∑_t a_t ∏_i (R(E i) w_{t,i})(m_i)` for all `m ∈ M`.
- `leviDistributionTransform_leviEmbedding B D c ν hν hh w hw hprod m`: for finite measures `ν i j`
  on `K_{N_i}` (with the Borel σ-algebras), the Levi product transform
  `Q = leviDistributionTransform B D c ν` satisfies

  `Q h(m) = ∑_t a_t ∏_i T_i(w_{t,i})(m_i)` for all `m ∈ M`,

  where `T_i = distributionTransform F (D i) (c i) (ν i)` is the transform of block `i`,
  `T_i v(x) = ∑_a c_i(a) ∫_{K_{N_i}} (R(D_i(a)) R(x) v)(k) dν_i(a)(k)`.

No hypothesis on the letters of the words is needed.

## Origin

This is the statement that a tensor product of distributions on the factors of `K_M = ∏_i K_{N_i}`
acts factorwise on tensor products of functions (Fubini's theorem for product measures), and that
block-diagonal left-invariant differential operators act on the corresponding tensor factor.

## Proof

- Single letter. By the curve formula (`rightDerivative_eq_deriv`, module `LeviCurve`),
  `R(Y_l) h(m)` is the derivative at `0` of `u ↦ h(m · exp(u Y_l))`. Since
  `exp(u Y_l) = mulSingle l (exp(u Y))` (`expCurve_blockLieEmbedding`), this is
  `u ↦ ∑_t a_t (∏_{i ≠ l} w_{t,i}(m_i)) · w_{t,l}(m_l exp(uY))`, whose derivative at `0` is computed
  termwise from `hasDerivAt_apply_mul_expCurve` for the smooth `w_{t,l}`.
- Block word: induction on the word, applying the single-letter case to `R(E) h` with the factors
  `w_{t,·}` updated at `l` to `R(E) w_{t,l}`.
- Levi word: for a duplicate-free list of block indices `is`, induction on `is` shows that
  `R(is.flatMap (fun i => (E i).map (blockLieEmbedding B i))) h(m)` is the sum of the products of
  the factors `R(E i) w_{t,i}` for `i ∈ is` and `w_{t,i}` otherwise, using
  `R(A ++ A') = R(A) ∘ R(A')`. The Levi word is the case of the list of all block indices.
- Transform. For `m ∈ M` the function `R(m) h` satisfies the hypothesis with the same
  coefficients and the factors `R(m_i) w_{t,i}`, since `h(m' m) = ∑_t a_t ∏_i w_{t,i}(m'_i m_i)`. By the Levi word case, the
  integrand of the `j`-th integral of `Q h(m)` at `k ∈ K_M` is
  `∑_t a_t ∏_i (R(D_i(j_i)) R(m_i) w_{t,i})(k_i)`. Each summand is continuous on the compact space
  `K_M`, hence integrable, and the integral of a product of functions of the separate coordinates
  against a product measure is the product of the integrals (`integral_fintype_prod_eq_prod`).
  Finally `∑_j (∏_i c_i(j_i)) ∏_i I_i(j_i) = ∏_i ∑_a c_i(a) I_i(a)` (`Finset.prod_univ_sum`),
  which is the product of the block transforms.
