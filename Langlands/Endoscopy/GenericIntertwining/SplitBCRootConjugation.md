# Root vectors of `Sp_{2n}` and `SO_{2n+1}` under monomial isometries

The module works with the Chevalley root vectors `rootVector b n K q` of
`Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure`. For the family `b` (`Sp_{2n}`
or `SO_{2n+1}`) and a position `q = (i, j)` in `roots b n`, the root vector is
`X_{(i,j)} = scale i j • skew (E_{ij})`, where `skew` is the map `A ↦ A − Jᵀ Aᵀ J` for the
Gram matrix `J = gram b n K`. Since `Jᵀ = J⁻¹`, `skew` takes values in the Lie algebra
`{X | Xᵀ J + J X = 0}` of the isometry group of `J` and is `2` times the identity on it, so it
is not a projection: when `2` is invertible, `skew / 2` is the projection onto that Lie
algebra. For example, for `Sp_2` in characteristic `0`, `skew E_{12} = 2 E_{12}`. The module
uses `skew` only through its compatibility with conjugation by isometries. The module shows that a
monomial matrix preserving `J`, whose coefficients are signs times the right powers of `2`,
permutes the root vectors up to sign. It also shows that the matrices of the Tits lifts of
signed permutations satisfy these hypotheses. All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure`.

## Main results

- `exists_conj_rootVector hW hWW' hJ hc` (with `2 ≠ 0` in `K`). Suppose `W` is monomial,
  `W_{kl} = c_l` if `ρ l = k` and `0` otherwise (`hW`), with `W W' = 1` (`hWW'`) and
  `Wᵀ J W = J` (`hJ`). Suppose also that every coefficient is
  `c_j = s_j · 2^{e(ρ j) − e(j)}` with `s_j² = 1`, where `e = latticeExp b n` is the exponent of
  `2` in the coordinates of the Chevalley lattice (`hc`). Then there are a permutation `σ` of
  `roots b n` and signs `ε_q = ±1` with `W X_q W' = ε_q X_{σ q}` for all `q`.
- `tits_coeff_sp a j`: the coefficients `coeff .symplectic K a j` of the Tits matrix of a signed
  permutation `a` for `Sp_{2n}` have the form `s · 2^{e(row j) − e(j)}` with `s² = 1`. For
  `Sp_{2n}` the exponents `e` vanish and the coefficients are signs.
- `tits_coeff_oddSO a j` (with `2 ≠ 0` in `K`): the coefficients `coeff .odd K a j` of the Tits
  matrix for `SO_{2n+1}` have the form `s · 2^{e(row j) − e(j)}` with `s² = 1`, where
  `ClassicalTits.row .odd a j` is the row of the nonzero entry in column `j`.

The Tits matrix is `ClassicalTits.matrix k K a i j = coeff k K a j` if `row k a j = i` and `0`
otherwise, so it has the shape of `hW` with `ρ = row k a` and `c = coeff k K a`.

## Auxiliary results

- Gram matrix: `gramSign` (the sign `J_{i i'}`, where `i' = i.rev`), `gram_apply`,
  `gramSign_mul_self`, `gramSign_ne_zero`, `gramSign_rev_mul`, and
  `gram_transpose_mul_gram : Jᵀ J = 1`.
- The map `skew`: `skew_conj` (for an isometry `W` with inverse `W'`,
  `W (skew A) W' = skew (W A W')`), `skew_smul`, `skew_single`
  (`skew E_{xy} = E_{xy} − J_{x x'} J_{y y'} E_{y' x'}`) and `skew_single_rev`
  (`skew E_{y' x'} = −J_{x x'} J_{y y'} skew E_{xy}`: the positions `(x, y)` and `(y', x')`
  give the same root space).
- Monomial matrices, under `hW`: `monomial_mul_apply`, `monomial_transpose_mul_apply`,
  `monomial_coeff_ne_zero` and `monomial_injective` (if `W` is invertible, then `c_j ≠ 0` and `ρ` is
  injective), `monomial_rev` (if `W` preserves `J`, then `ρ (j') = (ρ j)'`), and
  `monomial_conj_single` (`W E_{ij} W' = (c_i / c_j) E_{ρ i, ρ j}`).
- Scales: `scale_ne_zero`, `scale_rev` (`scale j' i' = scale i j`), `latticeExp_add_rev`, and
  `scale_conj`: for `ρ` injective and commuting with `i ↦ i'`,
  `scale i j · 2^{(e(ρ i) − e(i)) − (e(ρ j) − e(j))} = scale (ρ i) (ρ j)`.
- Positions of roots: `mem_roots_iff`; `rootRep q`, which is `q` if `q ∈ roots` and `(j', i')`
  otherwise, for `q = (i, j)`. It need not lie in `roots` (a diagonal position `(i, i)` gives
  `(i', i')`). `rootRep_mem`: if `ρ` is injective and commutes with `i ↦ i'`, then
  `rootRep (ρ i, ρ j) ∈ roots` for every `(i, j) ∈ roots`. `rootRep_injective` is injectivity of
  `(i, j) ↦ rootRep (ρ i, ρ j)` on `roots` under the same hypotheses, and `rootPerm` is the
  resulting permutation of `roots` (`rootPerm_apply`).
- `conj_rootVector`: `W X_{(i,j)} W' = (scale i j · c_i / c_j) • skew E_{ρ i, ρ j}`.
- `scale_mul_div_coeff`: under `hc`, `scale i j · c_i / c_j = s · scale (ρ i) (ρ j)` with
  `s² = 1`.
- Tits coefficients: `neg_one_pow_mul_self`, `latticeExp_oddSO`, `latticeExp_sp`, `leading_odd`,
  `leading_symplectic` (the leading coefficients `(−1)^{crossings} · (−2 or 1)` for
  `SO_{2n+1}` and `(−1)^{crossings} · (−1 or 1)` for `Sp_{2n}`), `sign_mul_inv_mul_self`,
  `latticeExp_coord_odd_of_lt`, `latticeExp_coord_odd_of_le` and `inv_mul_self_of_mul_self`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3. There the measures on unipotent radicals
come from a Chevalley basis of the splitting, and the Weyl representatives come from the
splitting (Tits representatives). That Tits representatives permute the Chevalley root vectors
up to sign is a standard fact about Chevalley groups: for a simple reflection it is
R. Steinberg, *Lectures on Chevalley groups*, Yale University (1967), §3, Lemma 19(a) at
`t = 1`, and the general case follows by composing the lifts of simple reflections. This
concerns the root vectors `X_β` only. The Cartan part `H_i` of a Chevalley basis is moved by
the Weyl group action, which need not permute the simple coroots (for `Sp_4` with
`H_1 = e_1 − e_2` and `H_2 = e_2`, the simple coordinate swap sends `H_2` to `H_1 + H_2`). The
module checks the statement about root vectors directly for the matrices of `Sp_{2n}` and
`SO_{2n+1}` in the Library's coordinates.

## Proofs

`exists_conj_rootVector`. Since `W W' = 1`, also `W' W = 1`. Then the coefficients are nonzero
and `ρ` is injective (`monomial_coeff_ne_zero`, `monomial_injective`), and `ρ` commutes with
`i ↦ i'` because `W` preserves `J` (`monomial_rev`). Let `σ = rootPerm`. For `q = (i, j)`,
`conj_rootVector` and `scale_mul_div_coeff` give
`W X_q W' = s · scale (ρ i) (ρ j) • skew E_{ρ i, ρ j} = s • X_{(ρ i, ρ j)}`.
If `(ρ i, ρ j) ∈ roots`, this is `s • X_{σ q}`. Otherwise `σ q = ((ρ j)', (ρ i)')`. By
`skew_single_rev` and `scale_rev`, `X_{(ρ i, ρ j)} = −J_{x x'} J_{y y'} X_{σ q}` with
`x = (ρ j)'`, `y = (ρ i)'`, and the factor is again a sign. Both kinds of sign are `±1`,
because their squares are `1`.

`skew_conj`. From `Wᵀ J W = J` and `W W' = 1` one gets `J W' = Wᵀ J`. From this and
`Jᵀ J = J Jᵀ = 1` one gets `W' = Jᵀ Wᵀ J`, then `Jᵀ = W Jᵀ Wᵀ`, and finally
`W Jᵀ = Jᵀ W'ᵀ`. Hence `W (Jᵀ Aᵀ J) W' = Jᵀ W'ᵀ Aᵀ Wᵀ J = Jᵀ (W A W')ᵀ J`, which is the
identity for `skew`.

`tits_coeff_sp`. The coefficient is a product of leading coefficients `±1` and their inverses,
so its square is `1`, and the exponents vanish.

`tits_coeff_oddSO`. Split on the column `j`, and then on whether `a` flips the coordinate; the
proof never infers the flip from the value of a coefficient (over `𝔽_3`, for instance, `−2 = 1`).
If `j < n`, the coefficient is the leading coefficient `(−1)^{crossings} · (−2 or 1)`
(`leading_odd`) and `e(j) = 0`. If `a` flips the coordinate, the factor is `−2`, the row lies
after the middle coordinate, and `e(row j) = 1`, so the coefficient is `s · 2^1` with the sign
`s = −(−1)^{crossings}`. If `a` does not flip it, the factor is `1`, the row stays before the
middle coordinate, and `e(row j) = 0`, so the coefficient is `(−1)^{crossings} · 2^0`. If
`j > n`, the coefficient is the inverse of the leading coefficient at `j'` and `e(j) = 1`. With
a flip, it is `s · 2^{−1}` for a sign `s`, and the row lies before the middle coordinate, so
`e(row j) − e(j) = −1`. Without a flip, it is a sign and the row lies after the middle
coordinate, so both exponents are `1`. The middle column `j = n` has coefficient
`(−1)^{#flips}` and row `j`.
