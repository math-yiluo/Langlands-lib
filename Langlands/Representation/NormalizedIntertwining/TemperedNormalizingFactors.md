# The normalizing factors in the strict tempered range

This module, in the namespace `Langlands.NormalizedIntertwining.TemperedStrict`, treats the
numerator and denominator of the normalizing factor

```text
r(σ, π, s) = ∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j)
                 (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))⁻¹
```

of C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, printed p. 607. The Library writes `L(x, π_i × π̃_j) = 1 / P_{ij}(q^{-x})` and
`ε(x, π_i × π̃_j, ψ) = c_{ij} q^{-m_{ij} x}`, with the polynomials `L i j = P_{ij}` and the pairs
`e i j = (c_{ij}, m_{ij})` given by `IsInversionPairFactors F ψ ν σ π L e`, and it defines

- `normalizingNumerator T σ L s = ∏_{inv(σ)} P_{ij}(q^{-(1 + s_i - s_j)})`,
- `normalizingDenominator T σ L e s = ∏_{inv(σ)} P_{ij}(q^{-(s_i - s_j)}) c_{ij} q^{-m_{ij}(s_i - s_j)}`.

The module shows that neither vanishes when the blocks are irreducible and tempered and
`Re(s_i - s_j) > 0` on the inversions of `σ`. Their forms as regular functions of the parameter,
`normalizingNumeratorRegular` and `normalizingDenominatorRegular` with the evaluation lemmas
`regularEval_normalizingNumeratorRegular` and `regularEval_normalizingDenominatorRegular`, are
in the module `PresentationCalculus`.

## Pole-freeness for tempered blocks

- `tempered_single_datum`: an irreducible tempered representation `π` of `GL_n(F)`, `n > 0`, is
  the standard module of a tempered Langlands datum with one block. The datum has the one-block
  shape, the block is a small realization `A ≅ π` (`padicIrreducibleSmoothSmallRealization`), and
  the exponent is `0`. The standard module of a one-block datum is the zero twist of its block
  (`singleBlockNormalizedProductEquiv`, `realPowerTwist_zero`), so it is equivalent to `π`.
- `isBlockPairLPolynomial_poleFree`: if `P` is the block pair L-polynomial of two irreducible
  tempered representations `π`, `π'`, then `P(z) ≠ 0` for `‖z‖ < 1`. Both ranks are positive,
  since otherwise `IsBlockPairLPolynomial` is `False`. Write `π`, `π'` as standard modules of
  one-block data. The defining property of `P` then says that `P` is the symmetric
  Rankin–Selberg L-polynomial of `π`, `π'`. By uniqueness this is the L-polynomial of
  `analyticTemperedLPolynomialData`, which has no zero in the open unit disc. This is the
  classical fact that `L(s, π × π')` is holomorphic in `Re s > 0` for tempered `π`, `π'`
  (H. Jacquet, I. Piatetski-Shapiro, J. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), §8.2(6) and Proposition (8.4)).
- `normalizingFactors_ne_zero_of_tempered`: if `IsInversionPairFactors F ψ ν σ π L e` holds, every
  block is irreducible and tempered, and `0 < Re(s_i - s_j)` for every inversion `(i, j)` of `σ`,
  then `normalizingNumerator T σ L s ≠ 0` and `normalizingDenominator T σ L e s ≠ 0`. The
  contragredient `π̃_j` is again irreducible (`SmoothRep.isIrreducible_contragredient_iff`, using
  admissibility of tempered representations) and tempered (`smoothContragredient`). So
  `P_{ij}(q^{-x}) ≠ 0` whenever `Re x > 0`, because then `‖q^{-x}‖ = q^{-Re x} < 1`. Every factor
  of the numerator is of this form with `x = 1 + s_i - s_j`, and every factor of the denominator
  with `x = s_i - s_j`, times the nonzero monomial `c_{ij} q^{-m_{ij} x}`
  (`epsilonMonomial_ne_zero`).
