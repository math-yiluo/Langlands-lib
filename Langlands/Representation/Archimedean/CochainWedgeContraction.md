# Wedge and contraction operators on alternating maps

This module is multilinear algebra for the Laplacian argument of harmonic theory on Lie
algebra cochains. It defines a wedge operator `ε` and a contraction `ι` on alternating maps,
computes `ι ε` and `ε ι`, proves `⟨ε φ, ψ⟩ = (q + 1) ⟨φ, ι ψ⟩` for a natural pairing of
alternating maps built from a sesquilinear form `H` and a finite family `E`, when `ι` is built
from the `H`-adjoints of the operators defining `ε`, and proves the positivity step: under
these adjointness hypotheses and for `H` Hermitian and positive definite, if a sum of
operators `ι_r ε_r + ε_r ι_r` kills `f` on all tuples of elements of `E`, then every `ε_r f`
and every `ι_r f` vanishes on all tuples of elements of `E`. When `E` spans, an alternating
map vanishing on all such tuples is zero (`alternatingMap_eq_zero_of_apply_comp_eq_zero`), so
the operators then vanish on all arguments. All declarations are in namespace
`Langlands.Archimedean`. The module
`Langlands.Representation.Archimedean.SpecialUnitaryRegularLaplacian` applies it to relative
cochains of `𝔰𝔩_n(ℂ)` with coefficients in `V ⊗ F`.

## Provenance

The content is standard and is derived here for that application. With `L = 𝔤` a Lie
algebra acting on `M` through commuting operators `T(x)`, `ε_T` is the Koszul
(Chevalley–Eilenberg) differential without the bracket terms, and `ι` is a contraction with a
fixed family `(S_β, E_β)`; when `E` is a basis, `S_β` the adjoint of `T(E_β)` and the pairing
the one defined below with `H` positive definite, the formal adjoint `ε^*` of `ε`
from `q`-forms to `(q + 1)`-forms is `(q + 1) ι`. The positivity argument
(a sum of operators `ε^* ε + ε ε^*` can kill `f` only if every `ε f` and `ε^* f` is zero,
because `⟨(ε^* ε + ε ε^*) f, f⟩ = ‖ε f‖² + ‖ε^* f‖²`) is the basic step of Hodge theory. For
relative Lie algebra cohomology with unitary coefficients it underlies Proposition 5.4(c) of
Vogan and Zuckerman, *Unitary representations with non-zero cohomology*, Compositio Math. 53
(1984) (printed p. 74), which they state with a reference to Borel and Wallach,
*Continuous cohomology, discrete subgroups, and representations of reductive groups*.

## Definitions

Let `R` be a commutative ring, `L` and `M` modules over `R`, and `P` a finite type.

- `wedgeFactor T g` (`T : L →ₗ End_R(M)`, `g` an alternating `q`-form on `L` with values in
  `M`): the linear map `x ↦ T(x) ∘ g` from `L` to the alternating `q`-forms.
- `wedgeOperator T g`: the alternating `(q + 1)`-form
  `(ε_T g)(x₀, …, x_q) = ∑_j (-1)^j T(x_j) g(x₀, …, x̂_j, …, x_q)`, defined as
  `AlternatingMap.alternatizeUncurryFin (wedgeFactor T g)`.
- `contractionOperator S E g` (`S : P → End_R(M)`, `E : P → L`, `g` an alternating
  `(q + 1)`-form): the alternating `q`-form `(ι g)(x₁, …, x_q) = ∑_β S_β g(E_β, x₁, …, x_q)`.
- `cochainPairing H E g g'` (over `ℂ`, `H : M →ₗ⋆ M →ₗ ℂ` sesquilinear): the number
  `∑_s H(g(E_{s_1}, …, E_{s_q}), g'(E_{s_1}, …, E_{s_q}))`, summed over all functions
  `s : Fin q → P`.

## Results

- `wedgeOperator_apply`, `contractionOperator_apply`: the defining formulas above.
- `map_cons_removeNth`: `g(a, y₀, …, ŷ_k, …, y_q) = (-1)^k g(y with y_k replaced by a)`.
- `contractionOperator_wedgeOperator_apply`:
  `ι(ε g)(y) = ∑_β S_β T(E_β) g(y) - ∑_k ∑_β S_β T(y_k) g(y with y_k replaced by E_β)`.
- `wedgeOperator_contractionOperator_apply`:
  `ε(ι g)(y) = ∑_k ∑_β T(y_k) S_β g(y with y_k replaced by E_β)`.
- `alternatingMap_eq_zero_of_apply_comp_eq_zero`: if every `x ∈ L` is a linear combination
  of the `E_β`, an alternating map vanishing on all tuples `(E_{s_1}, …, E_{s_q})` is zero.
- `sum_apply_update_eq_zero_of_contractionOperator_eq_zero`: if `ι g = 0`, then
  `∑_β S_β g(y with y_k replaced by E_β) = 0` for every `y` and every slot `k`.
- `cochainPairing_wedgeOperator`: if `H(T(E_β) z, z') = H(z, S_β z')` for all `β, z, z'`,
  then `⟨ε φ, ψ⟩ = (q + 1) ⟨φ, ι ψ⟩` for `φ` of degree `q` and `ψ` of degree `q + 1`.
- `re_cochainPairing_comm`, `re_cochainPairing_self_nonneg`,
  `apply_comp_eq_zero_of_re_cochainPairing_self`: for a Hermitian `H` the real part of the
  pairing is symmetric; for a positive semidefinite `H` it is nonnegative on the diagonal; for
  a positive definite `H`, `Re ⟨g, g⟩ ≤ 0` forces `g` to vanish on all tuples of `E`'s.
- `wedgeOperator_eq_zero_of_sum_laplacian`: let `(T_r, S_r)` be finitely many pairs with
  `H(T_r(E_β) z, z') = H(z, S_{r,β} z')`, and `H` Hermitian and positive definite. If
  `∑_r (ι_r ε_r f + ε_r ι_r f)` vanishes on all tuples of `E`'s for an `f` of degree `q + 1`,
  then for every `r`, `ε_r f` and `ι_r f` vanish on all tuples of `E`'s.
- `wedgeOperator_eq_zero_of_sum_laplacian_zero`: the same in degree `0`, where only the terms
  `ι_r ε_r f` occur: let `(T_r, S_r)` be finitely many pairs with
  `H(T_r(E_β) z, z') = H(z, S_{r,β} z')`, and `H` positive definite (`Re H(z, z) ≥ 0`, with
  equality only for `z = 0`; `H` need not be Hermitian). If `∑_r ι_r ε_r f = 0` for an `f` of
  degree `0`, then every `ε_r f` vanishes on all tuples of `E`'s.

## Proofs

`wedgeOperator_apply` unfolds `alternatizeUncurryFin`. `map_cons_removeNth` writes
`y = Fin.insertNth k (y k) (Fin.removeNth k y)` and uses `AlternatingMap.map_insertNth`
(moving an argument from slot `k` to the front costs `(-1)^k`). For `ι ε`, the term `j = 0`
of `ε g (E_β, y)` gives `T(E_β) g(y)`; the term `j = k + 1` is
`(-1)^{k+1} T(y_k) g(E_β, y with y_k removed)`, which `map_cons_removeNth` turns into
`-T(y_k) g(y with y_k replaced by E_β)`. For `ε ι`, the term `j = k` is
`(-1)^k T(y_k) ∑_β S_β g(E_β, y with y_k removed)`, and the signs cancel in the same way.

`alternatingMap_eq_zero_of_apply_comp_eq_zero` expands every argument in the family `E` by
multilinearity (`MultilinearMap.map_sum` and `map_smul_univ`). For
`sum_apply_update_eq_zero_of_contractionOperator_eq_zero`, evaluate `ι g = 0` at `y` with
`y_k` removed and apply `map_cons_removeNth`; the resulting sign `(-1)^k` is a unit.

For `cochainPairing_wedgeOperator`, expand `⟨ε φ, ψ⟩` as a sum over `j` and over
`s : Fin (q + 1) → P`, move `T(E_{s_j})` across `H` to `S_{s_j}`, and reindex the sum over `s`
by the bijection `s ↦ (s_j, s with s_j removed)` (`Fin.insertNthEquiv`). Each of the `q + 1`
values of `j` then contributes `⟨φ, ι ψ⟩`: the sign `(-1)^j` from removing `E_{s_j}` cancels the
sign from moving `E_{s_j}` to the front inside `ψ`.

For `wedgeOperator_eq_zero_of_sum_laplacian`, let `X_r = Re ⟨ε_r f, ε_r f⟩ ≥ 0` and
`Y_r = Re ⟨ι_r f, ι_r f⟩ ≥ 0`. By the adjointness, `X_r = (q + 2) Re ⟨f, ι_r ε_r f⟩` and
`Re ⟨f, ε_r ι_r f⟩ = (q + 1) Y_r` (using the symmetry of the real part). Pairing `f` with the
vanishing sum gives `∑_r (X_r + (q + 2)(q + 1) Y_r) = 0`, a sum of nonnegative terms, so
`X_r = Y_r = 0` for every `r`, and positive definiteness gives the vanishing on tuples of
`E`'s. The degree-`0` version is the same argument with the `Y_r` absent.
