# The Casimir homotopy on the Dolbeault complex: the proof

Lean module: `Langlands.Representation.Archimedean.DolbeaultCasimirHomotopy`. It proves
`Langlands.Archimedean.dolbeaultCasimirHomotopy : DolbeaultCasimirHomotopyStatement`
(statement and notation in `DolbeaultCasimirHomotopyStatement.md`). The identity on
`Λ^q 𝔭⁻` that it needs is `minusWedgeCasimirAnnihilation` (module
`MinusWedgeCasimirAnnihilation`): `Ω_𝔨 + Z` acts by zero on alternating maps on `𝔭⁻`.

## Notation

`G` is a Hermitian grading of a pair `(𝔤, K)` with projections `pr₊`, `pr₀`, `pr₋` onto `𝔭⁺`,
`𝔨`, `𝔭⁻`. For the Casimir data `(aᵢ, bᵢ)` write `Aᵢ = pr₀(aᵢ)`, `Bᵢ = pr₀(bᵢ)`,
`Xᵢ = pr₊(aᵢ)`, `Uᵢ = pr₋(bᵢ)`, `Z = Σᵢ [Xᵢ, Uᵢ] ∈ 𝔨`. For `X ∈ 𝔨`, `D_X` is the derivation
`argumentDerivation (minusBracket X)`: `(D_X g)(Y) = Σ_j g(Y₁, …, [X, Y_j], …, Y_q)`. For an
alternating map `c` with values in `Hom(E, V)` and `e ∈ E`, `c_e` is `Y ↦ c(Y)(e)`. The
`𝔨`-condition on a cochain `c` reads `X · c(Y)(e) = (D_X c_e)(Y) + c(Y)(X · e)` for `X ∈ 𝔨`
(`mem_dolbeaultCochains_iff`, which restates the definition).

## General lemmas

- `wedgeOperator_wedgeOperator_of_commute`: if the operators `T(x)` commute pairwise, then
  `ε_T ∘ ε_T = 0`. The composite is the alternatization of `(x, y) ↦ T(x) T(y) ∘ g`, which is
  symmetric in `(x, y)`; Mathlib's
  `AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric` gives zero.
- `apply_wedgeOperator_eq_argumentDerivation`: if `D` is linear on the arguments, `F` is an
  operator on the values with `F T(y) = T(D y) + T(y) F`, and `F ∘ g = D ⋆ g`, then
  `F ∘ ε_T g = D ⋆ ε_T g`. This is a direct computation with `Fin.removeNth` and
  `Function.update`.
- `sum_bilin_ad_eq` transports the `K`-invariance of `Σᵢ aᵢ ⊗ bᵢ` through a bilinear map;
  `sum_bilin_eq_of_tensor_symm` and `sum_bilin_lie_add_eq_zero` (from the module
  `MinusWedgeCasimirAnnihilation`) do the same for the symmetry and the `𝔤`-invariance.

## Facts about the grading

- For `X ∈ 𝔨`, the projections commute with `ad X` (`projPlus_lie_of_mem_kAlgebra` and its two
  companions), since `ad X` commutes with `ad H₀`. They commute with `Ad(k)`
  (`projPlus_ad`, `projMinus_ad`), since `Ad(k) H₀ = H₀`.
- `pr₊ ∘ ad H₀ = pr₊`, `pr₀ ∘ ad H₀ = 0`, `pr₋ ∘ ad H₀ = −pr₋` (`projPlus_lie_element`, …).
- `sum_bilin_eq_zero_of_eigen`: if `p ∘ ad H₀ = s p` and `p' ∘ ad H₀ = s' p'` with
  `s + s' ≠ 0`, then `Σᵢ γ(p aᵢ, p' bᵢ) = 0` for every bilinear `γ`; this is the invariance
  `hinv` for `x = H₀`.

## The Casimir operator in terms of the grading

`casimirOperator_apply_eq_grading`: for every `w ∈ V`,

`Ω_V w = Σᵢ Aᵢ Bᵢ w + 2 Σᵢ Xᵢ Uᵢ w − Z w`.

Write `aᵢ` and `bᵢ` as sums of their three components; of the nine sums
`Σᵢ pr(aᵢ) pr'(bᵢ) w`, the six with eigenvalue sum `≠ 0` vanish by
`sum_bilin_eq_zero_of_eigen`. The symmetry `hsym` turns `Σᵢ pr₋(aᵢ) pr₊(bᵢ) w` into
`Σᵢ Uᵢ Xᵢ w = Σᵢ Xᵢ Uᵢ w − Z w`.

## The core identity

`casimir_core`: for an alternating map `c` satisfying the `𝔨`-condition, any `Y` and `e`, with
`w = c(Y)(e)`,

`Σᵢ Xᵢ Uᵢ w + Σᵢ Aᵢ · (D_{Bᵢ} c_e)(Y) = ½ (Ω_V w − c(Y)((Ω_𝔨 − Z) · e))`.

Let `T₁ = Σᵢ Aᵢ Bᵢ w`, `T₂ = Σᵢ Aᵢ · (D_{Bᵢ} c_e)(Y)`, `N = Σᵢ (D_{Bᵢ} D_{Aᵢ} c_e)(Y)`,
`M′ = Σᵢ (D_{Bᵢ} c_{Aᵢ e})(Y)`, `R = Σᵢ Aᵢ · c(Y)(Bᵢ e)`, `R′ = Σᵢ Bᵢ · c(Y)(Aᵢ e)`,
`S = Σᵢ c(Y)(Aᵢ Bᵢ e)` and `S′ = Σᵢ c(Y)(Bᵢ Aᵢ e)`. The `𝔨`-condition gives

- `T₁ = T₂ + R` (condition for `Bᵢ` at `Y`, then `Aᵢ` applied);
- `T₂ = N + M′` (condition for `Aᵢ` at each `Y` with one slot changed);
- `R′ = M′ + S′` (condition for `Bᵢ` at the vector `Aᵢ e`);
- `Z w = (D_Z c_e)(Y) + c(Y)(Z e)`.

The symmetry `hsym`, through the bilinear maps `(u, v) ↦ pr₀(v) · c(Y)(pr₀(u) e)` and
`(u, v) ↦ c(Y)(pr₀(v) pr₀(u) e)`, gives `R = R′` and `S′ = S`.
`minusWedgeCasimirAnnihilation`, applied to `c_e`, gives `N + (D_Z c_e)(Y) = 0`. Finally
`(Ω_𝔨 − Z) e = Σᵢ Aᵢ Bᵢ e − Z e` (`UniversalEnvelopingAlgebra.lift_ι_apply`). With the formula
for `Ω_V w`, the identity is a linear combination of these equations (`linear_combination` with
the `module` normalization).

## The terms of `d̄h + hd̄`

`dolbeault_homotopy_add_apply`: by the Library formulas
`wedgeOperator_contractionOperator_apply` and `contractionOperator_wedgeOperator_apply`, for
`c` of degree `q + 1`,

`(d̄(hc) + h(d̄c))(Y)(e) = Σᵢ Xᵢ Uᵢ c(Y)(e) + Σ_k Σᵢ [Y_k, Xᵢ] · c(Y with Y_k ↦ Uᵢ)(e)`,

where `Y_k Xᵢ − Xᵢ Y_k` is replaced by `[Y_k, Xᵢ]` (`lieHom_bracket_apply'`). In degree `0`,
`dolbeault_homotopy_apply_zero` gives `h(d̄c)(e) = Σᵢ Xᵢ Uᵢ c(e)`.

`sum_lie_plus_update_eq`: for each `k`, the invariance `hinv` for `x = Y_k`, projected to
`𝔨 ⊗ 𝔭⁻` (`sum_bilin_lie_projPlus_eq` from the module `MinusWedgeCasimirAnnihilation`) and
applied to the bilinear map `(u, v) ↦ u · c(Y with Y_k ↦ pr₋ v)(e)`, gives

`Σᵢ [Y_k, Xᵢ] · c(Y with Y_k ↦ Uᵢ)(e) = Σᵢ Aᵢ · c(Y with Y_k ↦ [Bᵢ, Y_k])(e)`.

Summing over `k`, the cross terms are `Σᵢ Aᵢ · (D_{Bᵢ} c_e)(Y)`.

## Assembly of the theorem

- **(v)** and **(vi)**: `dolbeault_homotopy_add_apply` (respectively
  `dolbeault_homotopy_apply_zero`), `sum_lie_plus_update_eq` and `casimir_core`. In degree `0`
  the derivation terms are empty sums.
- **(i)** `d̄` preserves cochains. The `𝔨`-condition: `apply_wedgeOperator_eq_argumentDerivation`
  with `T(Y) = π(Y) ∘ −`, `D = ad X` on `𝔭⁻` and `F(φ) = π(X) ∘ φ − φ ∘ σ(X)`; the relation
  `F T(Y) = T([X, Y]) + T(Y) F` holds because `π` is a Lie algebra map. The `K`-condition: by
  the covariance `ρ(k) π(Y) = π(Ad(k) Y) ρ(k)` termwise in the formula for `d̄`.
- **(ii)** `d̄ ∘ d̄ = 0`: `wedgeOperator_wedgeOperator_of_commute`, since `π(Y)` and `π(Y′)`
  commute for `Y, Y′ ∈ 𝔭⁻` (`𝔭⁻` is abelian, `lie_minus_minus`).
- **(iii)** `h` preserves cochains. The `𝔨`-condition: the `𝔨`-condition of `c` at
  `(Uᵢ, Y)`, split into the slot `0` and the others (`Fin.sum_univ_succ`, `Fin.cons_update`),
  and `X Xᵢ = Xᵢ X + [X, Xᵢ]`, leave the two sums of `sum_plus_cons_lie_eq_zero`, which cancel by
  `hinv` for `x = X` (with `pr₊ [X, aᵢ] = [X, Xᵢ]`, `pr₋ [X, bᵢ] = [X, Uᵢ]`). The
  `K`-condition: the covariance, the `K`-condition of `c`, and the `K`-invariance `hK` through
  `(u, v) ↦ pr₊(u) · c(pr₋ v, Ad(k) Y)(k · e)`, with `pr₊ ∘ Ad(k) = Ad(k) ∘ pr₊` and
  `pr₋ ∘ Ad(k) = Ad(k) ∘ pr₋`.
- **(iv)** naturality: termwise, from `φ ∘ π(X) = π′(X) ∘ φ`.
- **(vii)**: substitution of `(Ω_𝔨 − Z)_E = c_E · 1` in (v) and (vi).

The symmetry `hsym` is used in `casimirOperator_apply_eq_grading`, in `casimir_core` and through
`minusWedgeCasimirAnnihilation`; the invariance `hinv` in these three, in
`sum_lie_plus_update_eq` and in (iii); the
`K`-invariance `hK` only in the `K`-condition of (iii); the covariance of `V` only in the
`K`-conditions of (i) and (iii).
