# The lowest `U(n)`-type vector of a sorted complex principal series

Module: `Langlands.Representation.Archimedean.LowestKTypeVector`, namespace
`Langlands.Archimedean.LowestKType`.

Notation:
* `SF n ds` (abbreviation): the `U(n)`-finite functions
  `kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)` of the standard module of
  a list `ds` of complex characters.
* `M = minorMonomial c e` and `minorWeight c e i = e + ∑_{j : n - (j + 1) ≤ i} c_j`, from
  `ComplexLowestKTypeMultOne` and `ComplexMinorProduct`. For diagonal `t`,
  `M(t κ) = ∏_i t_i^{minorWeight c e i} M(κ)`, because row `i` lies in the bottom `j + 1` rows
  exactly when `n - (j + 1) ≤ i`.
* `complexCompactAction π Z = π(1 ⊗ skewPart Z + i ⊗ imPart Z)`, from
  `ComplexLanglandsLowestKTypeStatement`.

## Results

* `exists_minorMonomial_vector`: let `d : Fin n → ComplexCharacterData` have weights
  `(d i).weight = minorWeight c e i`. Then some `f ∈ SF n (List.ofFn d)` satisfies
  `f(κ) = M(κ)` for all `κ ∈ U(n)`.
* `skewPart Z = (Z - Zᴴ)/2` and `imPart Z = (Z + Zᴴ)/(2i)` are skew-Hermitian
  (`star_skewPart`, `star_imPart`), and `skewPart Z + i · imPart Z = Z`
  (`skewPart_add_I_smul_imPart`). `complexCompactAction_apply` unfolds the action into
  `π(1 ⊗ skewPart Z) v + i · π(1 ⊗ imPart Z) v`.
* `lie_apply_of_minorMonomial`: if `f ∈ SF n ds` restricts to `M` on `U(n)` and `Y` is
  skew-Hermitian, then `(π(1 ⊗ Y) f)(κ) = R(Y) minorFun(κ)` for `κ ∈ U(n)`.
* `complexCompactAction_apply_of_minorMonomial`: for every complex matrix `Z`,
  `(complexCompactAction π Z f)(κ) = R(Z) minorFun(κ)` on `U(n)`.
* `rightWt c e p = e + ∑_{j ≥ p} c_j`: the weight of `M` under right multiplication by the
  diagonal, since column `p` lies in the first `j + 1` columns exactly when `p ≤ j`.
* `rightCharDeriv_single_ne`, `rightCharDeriv_single_self`: the derivative of the right
  character of `M` vanishes at `E_pq` for `p ≠ q` and equals `rightWt c e p` at `E_pp`.
* `SF.ext_unitary`: two functions of `SF n ds` that agree on `U(n)` are equal.
* `complexCompactAction_minorVector_of_upper`: for upper triangular `Z`,
  `complexCompactAction π Z f = rightCharDeriv c e Z • f`.
* `minorVector_ne_zero`, `isHighestWeightVector_minorVector`: `f ≠ 0`, and `f` is a highest
  weight vector of weight `p ↦ rightWt c e p` for `complexCompactAction`
  (`GLPRV.IsHighestWeightVector`).

## Proof

* `exists_minorMonomial_vector` applies the Library's `complexPrincipalSeriesExtension`. Its
  hypotheses are the following.
  * `κ ↦ M(κ)` is continuous on `U(n)` (`continuous_minorMonomial_unitary`).
  * Its right translates span a finite-dimensional space
    (`finiteDimensional_minorMonomial_unitary`, the restriction of
    `minorFun_mem_kFiniteVectors`).
  * It transforms under the diagonal phases by the character of `List.ofFn d`
    (`principalSeriesCharacter_ofFn_phase`), by `minorMonomial_upper_mul` and the weight
    hypothesis.
* `lie_apply_of_minorMonomial`: the `(𝔤, K)`-module axiom (`hasDerivAt_skewExp`), applied to
  evaluation at `κ` (`evalAt`), computes `(π(1 ⊗ Y) f)(κ)` as the derivative of
  `t ↦ f(κ exp(tY)) = M(κ exp(tY))` at `0`. The chain rule with
  `differentiableAt_minorMonomial` computes the same derivative as `R(Y) minorFun(κ)`.
* `complexCompactAction_apply_of_minorMonomial`: combine the two skew-Hermitian parts, using
  `rightDerivative_minorFun_I_smul` (module `LowestKTypeHolomorphic`) and additivity of `R`
  in the direction (`rightDerivative_add_dir'`).
* For upper triangular `Z`, the Library's `rightDerivative_minorFun` gives
  `R(Z) minorFun = rightCharDeriv c e Z · minorFun`.
  * For `p ≠ q`, the curve `1 + t E_pq` is a transvection with unit diagonal, so the right
    character is constant.
  * For `p = q`, the right character of `1 + t E_pp` is `(1 + t)^{rightWt c e p}`
    (`rightChar_one_add_single_self`).
* `SF.ext_unitary` is `ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary`.
* `minorVector_ne_zero` evaluates at the antidiagonal unitary `revUnitary n`, where
  `M ≠ 0` (`minorMonomial_revUnitary_ne_zero`).

## Provenance

The `U(n)`-types are parametrized by decreasing integer sequences (highest weights), with
positive roots `e_i - e_j` for `i < j`: D. A. Vogan, Jr., *The unitary dual of GL(n) over an
archimedean field*, Invent. Math. 83 (1986), 449–505, (5.2)–(5.4), p. 459. The vector `f`
constructed here spans the highest weight line of the lowest `U(n)`-type of the sorted standard
module. The construction through minor monomials is derived; no literature statement is claimed
for it.
