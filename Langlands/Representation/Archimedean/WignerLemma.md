# Wigner's lemma for relative Lie algebra cohomology

This module proves Wigner's lemma for the relative Lie algebra cohomology
`H^q(𝔤, 𝔨; V ⊗ W)` of the module `Langlands.Representation.Archimedean.RelativeLieCohomology`:
if the difference `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` of two Casimir-type operators is bijective on
`V ⊗ W`, then every `H^q(𝔤, 𝔨; V ⊗ W)` vanishes. The proof is an explicit cochain homotopy.
All declarations are in namespace `Langlands.Archimedean`.

## Source

Vogan and Zuckerman, *Unitary representations with non-zero cohomology*, Compositio
Math. 53 (1984), Proposition 5.4(b) (printed p. 74): for an irreducible unitary
representation with Harish-Chandra module `H_K` and a finite-dimensional irreducible
representation `F`, `H^*(𝔤, 𝔨; H_K ⊗ F) = 0` unless the Casimir operator acts by the same
scalar on `H_K` and on `F`. For Proposition 5.4 they refer to Borel and Wallach,
*Continuous cohomology, discrete subgroups, and representations of reductive groups*
(reference [2] of the paper); after Theorem 5.5 (printed p. 74) they derive its vanishing
statement from Theorem 5.3(b) and "Wigner's lemma", the name used here.

The module proves the vanishing in a more general algebraic form. When `Ω_π = c` and
`Ω_σ = c'` are scalars over a field and `V ⊗ W ≠ 0`, the operator
`Ω_π ⊗ 1 - 1 ⊗ Ω_σ = (c - c')·1` is bijective exactly when `c ≠ c'`, which is the case of
Proposition 5.4(b); `casimirDifference_eq_rTensor` and `bijective_casimirDifference` treat
the case where only `Ω_σ` is known to be a scalar. The module itself does not specialize to
a particular Lie algebra or Casimir element, and it uses neither unitarity, nor
irreducibility, nor finite dimensionality.

## Setting

Throughout, `R` is a commutative ring, `L` (written `𝔤`) a Lie algebra over `R`, `ι` a
finite type and `a, b : ι → 𝔤` a family of pairs. Two hypotheses on the tensor
`∑ᵢ aᵢ ⊗ bᵢ ∈ 𝔤 ⊗_R 𝔤` appear:

- `hsym`: it is symmetric, `∑ᵢ aᵢ ⊗ bᵢ = ∑ᵢ bᵢ ⊗ aᵢ`;
- `hinv`: it is `𝔤`-invariant, `∑ᵢ ([x, aᵢ] ⊗ bᵢ + aᵢ ⊗ [x, bᵢ]) = 0` for every `x ∈ 𝔤`.

Both hold for the Casimir tensor `∑ᵢ aᵢ ⊗ bᵢ` of a nondegenerate invariant symmetric bilinear
form `B` on a finite-dimensional Lie algebra over a field, with `(aᵢ)` a basis and `(bᵢ)` the
`B`-dual basis; then `Ω_π` below is the action of the Casimir element of `B`. Representations
are Lie algebra homomorphisms `π : 𝔤 → End_R(V)` and `σ : 𝔤 → End_R(W)`, and `𝔤` acts on
`V ⊗_R W` by `lieTensorRepresentation π σ`, `x ↦ π(x) ⊗ 1 + 1 ⊗ σ(x)`.

## Definitions

- `casimirOperator a b π`: the operator `Ω_π = ∑ᵢ π(aᵢ) π(bᵢ)` on `V`
  (`casimirOperator_apply` gives its value at a vector).
- `wignerOperator π σ`: the `R`-linear map `Y ↦ T(Y) = π(Y) ⊗ 1 - 1 ⊗ σ(Y)` from `𝔤` to
  `End_R(V ⊗ W)` (`wignerOperator_tmul`: `T(Y)(v ⊗ w) = π(Y)v ⊗ w - v ⊗ σ(Y)w`).
- `casimirDifference a b π σ`: the operator `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` on `V ⊗ W`.
- `consLinearMap f x`: for an alternating `(q + 1)`-linear map `f` and `x : Fin q → 𝔤`, the
  linear map `u ↦ f(u, x₀, …, x_{q-1})` (`consLinearMap_apply`).
- `wignerHomotopy a b π σ q`: the map from alternating `(q + 1)`-linear maps
  `f : 𝔤^{q+1} → V ⊗ W` to alternating `q`-linear maps,
  `(H f)(x₀, …, x_{q-1}) = ∑ᵢ T(bᵢ) f(aᵢ, x₀, …, x_{q-1})`, built as
  `∑ᵢ T(bᵢ) ∘ f.curryLeft (aᵢ)` (`wignerHomotopy_apply` gives its value).

## Results

Tensor identities:

- `sum_bilinear_eq_of_sum_tmul_eq`: an `R`-bilinear map `B` with
  `∑ᵢ xᵢ ⊗ yᵢ = ∑ᵢ x'ᵢ ⊗ y'ᵢ` satisfies `∑ᵢ B(xᵢ, yᵢ) = ∑ᵢ B(x'ᵢ, y'ᵢ)`.
- `sum_bilinear_lie_eq_zero`: under `hinv`, `∑ᵢ (B([x, aᵢ], bᵢ) + B(aᵢ, [x, bᵢ])) = 0` for
  every bilinear `B` and every `x`.

Casimir-type operators:

- `casimirOperator_commute` (`hinv`): `π(x) Ω_π = Ω_π π(x)` for every `x ∈ 𝔤`.
- `casimirOperator_symm` (`hsym`): `Ω_π = ∑ᵢ π(bᵢ) π(aᵢ)`.
- `lieTensorRepresentation_wignerOperator`: on `V ⊗ W`,
  `x · T(Y)t = T(Y)(x · t) + T([x, Y])t`.
- `sum_wignerOperator_lieTensorRepresentation` (`hsym`):
  `∑ᵢ T(bᵢ)(aᵢ · t) = (Ω_π ⊗ 1 - 1 ⊗ Ω_σ) t` for every `t ∈ V ⊗ W`.
- `casimirDifference_commute` (`hinv`): `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` commutes with the action of
  every `x ∈ 𝔤` on `V ⊗ W`.
- `casimirDifference_eq_rTensor`: if `Ω_σ = c · 1` with `c ∈ R`, then
  `Ω_π ⊗ 1 - 1 ⊗ Ω_σ = (Ω_π - c · 1) ⊗ 1`.
- `bijective_casimirDifference`: if moreover `Ω_π - c · 1` is bijective on `V`, then
  `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` is bijective on `V ⊗ W`.
- `sum_lieTensorRepresentation_wignerOperator` (`hinv`): for every linear map
  `g : 𝔤 → V ⊗ W` and `y ∈ 𝔤`,
  `∑ᵢ y · T(bᵢ) g(aᵢ) = ∑ᵢ T(bᵢ)(y · g(aᵢ)) + ∑ᵢ T(bᵢ) g([aᵢ, y])`.

Cochains (for a representation `π` on `V` and the differential
`chevalleyEilenbergDifferential` of the module `RelativeLieCohomology`):

- `mem_relativeCochains_iff`: membership in `relativeCochains π 𝔨 q` unfolded.
- `compAlternatingMap_mem_relativeCochains`: a linear map `E` on `V` with
  `E π(y) = π(y) E` for all `y ∈ 𝔨` sends relative cochains to relative cochains.
- `chevalleyEilenbergDifferential_compAlternatingMap`: a linear map `E` with `E π(y) = π(y) E`
  for all `y ∈ 𝔤` satisfies `d(E ∘ f) = E ∘ d f`.
- `neg_one_pow_succ_val`, `removeNth_succ_cons`: `(-1)^(j+1) = -(-1)^j`, and deleting entry
  `j + 1` of `(u, x₀, …, x_q)` leaves `(u, x₀, …, x̂_j, …, x_q)`.
- `chevalleyEilenbergDifferential_cons`: the differential of an alternating
  `(q + 1)`-linear map `f`, expanded along the first argument:

  `(d f)(u, x₀, …, x_q) = π(u) f(x₀, …, x_q) - ∑_j (-1)^j (π(x_j) f(u, x₀, …, x̂_j, …, x_q)
    + f([u, x_j], x₀, …, x̂_j, …, x_q)
    + ∑_{i < j} f(u, x₀, …, x_{i-1}, [x_i, x_j], x_{i+1}, …, x̂_j, …, x_q))`.

The homotopy and the vanishing theorem, with `d` the differential of
`lieTensorRepresentation π σ` and `D = Ω_π ⊗ 1 - 1 ⊗ Ω_σ`:

- `wignerHomotopy_identity` (`hsym`, `hinv`): for every alternating `(q + 1)`-linear `f`
  and every `x ∈ 𝔤^{q+1}`, `(d (H f))(x) + ∑ᵢ T(bᵢ)((d f)(aᵢ, x)) = D(f(x))`. The second
  summand is `(H (d f))(x)`, written out, so this is `d H + H d = D` in degree `q + 1`.
- `wignerHomotopy_identity_zero` (`hsym`): in degree `0`, `∑ᵢ T(bᵢ)((d f)(aᵢ)) = D(f())`,
  that is `H d = D`.
- `wignerHomotopy_mem_relativeCochains` (`hinv`): for every Lie subalgebra `𝔨`, `H` maps
  `relativeCochains (lieTensorRepresentation π σ) 𝔨 (q + 1)` into the relative cochains of
  degree `q`.
- `subsingleton_relativeLieAlgebraCohomology_of_bijective` (`hsym`, `hinv`): **Wigner's
  lemma.** If `D` is bijective, then for every Lie subalgebra `𝔨` and every `q`,
  `relativeLieAlgebraCohomology (lieTensorRepresentation π σ) 𝔨 q` is a subsingleton, that is
  `H^q(𝔤, 𝔨; V ⊗ W) = 0`.

## Proofs

**Tensor identities.** Both apply `TensorProduct.lift B` to the given equality of tensors.
`casimirOperator_commute` applies `sum_bilinear_lie_eq_zero` to `B(u, u') = π(u) π(u')` and
expands `π([x, u]) = π(x)π(u) - π(u)π(x)`; `casimirOperator_symm` applies
`sum_bilinear_eq_of_sum_tmul_eq` to the same `B`.

**`lieTensorRepresentation_wignerOperator`** is checked on pure tensors, where it is the
expansion of `π([x, Y]) = [π(x), π(Y)]` and `σ([x, Y]) = [σ(x), σ(Y)]`.

**`sum_wignerOperator_lieTensorRepresentation`.** On a pure tensor `v ⊗ w`,
`T(bᵢ)(aᵢ · (v ⊗ w))` expands into `π(bᵢ)π(aᵢ)v ⊗ w - π(aᵢ)v ⊗ σ(bᵢ)w + π(bᵢ)v ⊗ σ(aᵢ)w
- v ⊗ σ(bᵢ)σ(aᵢ)w`. Summed over `i`, the two middle terms cancel by `hsym` (applied to
`B(u, u') = π(u)v ⊗ σ(u')w`) and the outer terms give `Ω_π v ⊗ w - v ⊗ Ω_σ w` by
`casimirOperator_symm`.

**`casimirDifference_commute`** follows on pure tensors from `casimirOperator_commute` for
`π` and for `σ`. **`casimirDifference_eq_rTensor`** is checked on pure tensors, using
`v ⊗ c w = c v ⊗ w`. **`bijective_casimirDifference`** writes `D` as `(Ω_π - c) ⊗ 1` and
uses the linear equivalence `LinearEquiv.rTensor W e` for the linear equivalence `e` given by
the bijective map `Ω_π - c`.

**`sum_lieTensorRepresentation_wignerOperator`.** By
`lieTensorRepresentation_wignerOperator`, `y · T(bᵢ) g(aᵢ) = T(bᵢ)(y · g(aᵢ)) + T([y, bᵢ]) g(aᵢ)`.
By `hinv` applied to `B(u, u') = T(u') g(u)`, `∑ᵢ T([y, bᵢ]) g(aᵢ) = -∑ᵢ T(bᵢ) g([y, aᵢ])
= ∑ᵢ T(bᵢ) g([aᵢ, y])`.

**`chevalleyEilenbergDifferential_cons`.** Split both sums of the definition of `d f` at
`(u, x)` into the index `0` and the indices `j + 1` (`Fin.sum_univ_succ`). The term `j = 0`
of the first sum is `π(u) f(x)`, and the inner sum for `j = 0` is empty. For `j + 1`, the
sign is `-(-1)^j`, deleting entry `j + 1` leaves `(u, x̂_j)` (`removeNth_succ_cons`), and in
the inner sum the index `i = 0` puts `[u, x_j]` in front (`Fin.update_cons_zero`) while the
indices `i + 1` with `i < j` update the tuple after `u` (`Fin.cons_update`).

**`wignerHomotopy_identity`.** By `chevalleyEilenbergDifferential_cons` and
`sum_wignerOperator_lieTensorRepresentation`, `∑ₗ T(bₗ)((d f)(aₗ, x))` is `D(f(x))` minus
`∑_j (-1)^j` times the sum of three terms: `∑ₗ T(bₗ)(x_j · f(aₗ, x̂_j))`,
`∑ₗ T(bₗ) f([aₗ, x_j], x̂_j)`, and the bracket terms `∑_{i<j} ∑ₗ T(bₗ) f(aₗ, …, [x_i, x_j], …)`.
By definition of `d` and `H`, `(d (H f))(x)` is `∑_j (-1)^j ∑ₗ x_j · T(bₗ) f(aₗ, x̂_j)` plus
the same bracket terms. By `sum_lieTensorRepresentation_wignerOperator` with
`g = consLinearMap f x̂_j` and `y = x_j`, `∑ₗ x_j · T(bₗ) f(aₗ, x̂_j)` equals the sum of the
first two terms. Everything except `D(f(x))` cancels.

**`wignerHomotopy_identity_zero`.** In degree `0` the differential at the single argument
`aᵢ` is `aᵢ · f()`, and the claim is `sum_wignerOperator_lieTensorRepresentation`.

**`wignerHomotopy_mem_relativeCochains`.** If an argument `x_i` lies in `𝔨`, then so does
entry `i + 1` of `(aₗ, x)`, and every summand `T(bₗ) f(aₗ, x)` of `(H f)(x)` is `0`. For
`y ∈ 𝔨`, `sum_lieTensorRepresentation_wignerOperator` (with `g = consLinearMap f x`) and
skew-symmetry of the bracket give `y · (H f)(x) = ∑ₗ T(bₗ)(y · f(aₗ, x)) - ∑ₗ T(bₗ) f([y, aₗ], x)`.
The `𝔨`-equivariance of `f`, split into the entry `0` and the entries `i + 1`, gives
`y · f(aₗ, x) = f([y, aₗ], x) + ∑ᵢ f(aₗ, x₀, …, [y, x_i], …)`. Hence
`y · (H f)(x) = ∑ᵢ (H f)(x₀, …, [y, x_i], …)`, after exchanging the two finite sums.

**`subsingleton_relativeLieAlgebraCohomology_of_bijective`.** Let `E` be the inverse of `D`
(`LinearEquiv.ofBijective`). Since `D` commutes with the action of `𝔤`
(`casimirDifference_commute`), so does `E`. By `Submodule.Quotient.subsingleton_iff` it
suffices that every relative cocycle `z` of degree `q` is a relative coboundary.

- Degree `0`: the relative coboundaries are `⊥`, so `z = 0` is needed. Since `d z = 0`,
  `wignerHomotopy_identity_zero` gives `D(z()) = 0`, hence `z() = E(D(z())) = 0`.
- Degree `q + 1`: put `h = E ∘ H z`. It is a relative cochain of degree `q` by
  `wignerHomotopy_mem_relativeCochains` and `compAlternatingMap_mem_relativeCochains`.
  By `chevalleyEilenbergDifferential_compAlternatingMap` and `wignerHomotopy_identity` with
  `d z = 0`, `(d h)(x) = E((d (H z))(x)) = E(D(z(x))) = z(x)`, so `d h = z`.
