# The regular unitary representations of `GL_n(ℂ)` are tempered principal series

Module: `Langlands.Representation.RealReductive.ComplexRegularUnitaryTempered`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

## Main result

`exists_tempered_model`: let `κ` be strictly decreasing and integral, and let `P` be a unitary
irreducible representation of `GL_n(ℂ)` with the infinitesimal character of
`(-w₀κ, κ)` (`baseChangeWeight κ`). Then there are characters `d_0, …, d_{n-1}` and a
permutation `σ` such that:
* every `d_a` has exponent `0` and weight `2 λ_{σ a}`, where `λ = regularWeight κ = -w₀κ + ρ`;
* some bijective intertwining map exists from the `U(n)`-finite functions of the standard
  module of `d` to the `U(n)`-finite vectors of `P`, for `(kRep P, gkLie P)`.

## Proof

1. The Library's Langlands classification `complexLanglandsQuotient` applies to
   `(kRep P, gkLie P)`, which is irreducible and admissible (`isIrreducible`, `isAdmissible`).
   It gives characters `d` in the Langlands order and a nonzero intertwining map `A`.
2. `perm_blockExponent` and `exists_perm_of_perm_ofFn` give permutations `σ`, `σ'` with
   `t_a + l_a/2 = λ_{σ a}` and `t_a - l_a/2 = -λ_{rev(σ' a)}`.
   Put `x = rev ∘ σ' ∘ σ⁻¹`. Then `l_a = λ_{σ a} + λ_{x(σ a)}`, and
   `2 t_a = λ_{σ a} - λ_{x(σ a)}`.
3. The lowest `U(n)`-type theorem `complexLanglandsLowestKType` gives a highest weight vector
   `v` of weight `η` for the complexified compact action, where `η` is the decreasing
   rearrangement of `l`. By `complexCompactAction_gkLie` it is a highest weight vector for
   `Z ↦ P.lie (Z, -Zᵀ)`.
4. The Dirac bound `complexDiracBound` applies with:
   * the skew-Hermitian action `P.lie` (`inner_lie_complexification`);
   * the Casimir scalars of `factorCasimir_eq`;
   * the orbit span of `v` (`lie_compactPair_mem_orbitSpan`).

   With `casimir_sum` it gives `‖2λ‖² ≤ ‖γ + ρ‖²`, where `γ` is the decreasing rearrangement
   of `η - ρ`.
5. If `x ≠ 1`, the weight inequality `diracWeightInequality` for `λ` (whose gaps are at least
   `2` by `two_mul_sub_le_regularWeight`) gives `‖γ + ρ‖² < ‖2λ‖²`, a contradiction. Hence
   `x = 1`, every exponent is `0`, and `l_a = 2λ_{σ a}`.
6. The standard module is then tempered, so it is irreducible
   (`complexTemperedStandardIrreducible`). Its kernel `ker A` is a proper submodule, hence `0`,
   and `A` is surjective onto the irreducible `P`-module
   (`surjective_of_isComplexStandardIntertwining`).

## Sources

* Langlands classification for `GL_n(ℂ)`: A. W. Knapp, *Local Langlands correspondence: the
  archimedean case*, Proc. Sympos. Pure Math. 55, Part 2 (1994), (4.1)–(4.5) and Theorems 4–5,
  printed pp. 405–406.
* Lowest `K`-types: D. A. Vogan, Jr., *The unitary dual of GL(n) over an archimedean field*,
  Invent. Math. 83 (1986), Theorem 4.9, printed p. 459, and Theorem 6.4, printed p. 464.
* The Dirac inequality: R. Parthasarathy, *Dirac operator and the discrete series*, Ann. of
  Math. 96 (1972), in the form of Borel–Wallach (2000), II.6.11–6.12, printed pp. 46–47.
* The component of `V_η ⊗ V_ρ`: K. R. Parthasarathy, R. Ranga Rao and V. S. Varadarajan, Ann.
  of Math. 85 (1967), Corollary 1 to Theorem 2.1, printed p. 394.
