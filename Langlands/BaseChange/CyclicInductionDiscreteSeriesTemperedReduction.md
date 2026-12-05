# Reduction: `κ`-lifts of discrete series are tempered

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedReduction` defines the
proposition `CyclicInductionDiscreteSeriesTemperedReductionStatement.{u, v, uV, uW}` and proves
it as `cyclicInductionDiscreteSeriesTempered_of_inputs`. The proposition states that
`CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}` (Henniart–Herb 1995, 5.3,
Corollary 2) follows from four statements:

1. `CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW}` (Henniart–Herb 8.1, Theorem
   (A)(i)): an irreducible square-integrable `τ` of `GL_m(E)` has a `κ`-lift `π'` on a carrier
   in universe `uV` that is irreducible, admissible, unitarizable and generic;
2. `CyclicInductionKappaLiftUniqueStatement.{u, v, uV, uV, uW}` (Henniart–Herb 3.11,
   Corollary): two irreducible admissible `κ`-lifts of the same irreducible admissible `τ` are
   isomorphic;
3. `CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW}` (Henniart–Herb 5.1,
   Theorem (b), with `τ' = τ̌`): for an irreducible admissible `κ`-lift `π` of `τ`,
   `L(s, π × π̌) = ∏_{k < d} L(s, τ × (τ ∘ σ₀^k)ˇ)`, in the form `P = ∏_k Q_k(X^f)` with
   `q_E = q_F^f`;
4. `RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement.{u, uV}`: an irreducible
   admissible unitarizable generic representation of `GL_n(F)` whose self-pair L-polynomial has
   no zero in the open unit disk (no pole of `L(s, π × π̌)` with `Re s > 0`) is tempered.

Statement 1 is in `Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement`, statement 2
in `Langlands.BaseChange.CyclicInductionKappaLiftUniqueStatement`, statement 3 in
`Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorStatement` and statement 4 in
`Langlands.Representation.RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement`. This
module does not prove any of them. Statement 3 is used only for the lift `π'` of statement 1,
which is unitarizable and generic, so statement 4 applies to it.

## Square-integrable pairs have no poles with `Re s > 0`

`localFieldSquareIntegrablePair_eval_ne_zero` proves, over a nonarchimedean local field `K` of
characteristic zero given by instances: if `τ` and `τ'` are irreducible square-integrable
representations of `GL_n(K)`, `n > 0`, and `Q` is the L-polynomial of `τ × τ̌'`
(`AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν τ (smoothContragredient τ') Q`, any `ψ`,
`ν`), then `Q(z) ≠ 0` for `‖z‖ < 1`. This is the Library's theorem
`RankinSelberg.IsPadicSymmetricLPolynomial.eval_ne_zero_of_squareIntegrable` for p-adic fields
(an additive Haar measure that need not be self-dual), transported to `K`:

- `K` is realized as the p-adic field `CharZeroLocalField.padicField K` with topological data
  `CharZeroLocalField.topologicalData K`; by `PadicField.TopologicalData.eq_canonicalTopologicalData`
  these data are the canonical ones, under which the all-field relations
  `IsPadicRankLPolynomial` and `JacquetLanglands.IsSquareIntegrable` are the p-adic relations
  `IsPadicSymmetricLPolynomial` and `IsSquareIntegrable` (the private theorem
  `topologicalDataSquareIntegrablePair_eval_ne_zero`);
- at the canonical topology (the private theorem `padicSquareIntegrablePair_eval_ne_zero`), the
  smooth contragredient `τ̌'` is irreducible (`CompactSplitting.isIrreducible_smoothContragredient`,
  with `compactOpen_cofinal` and the admissibility of square-integrable representations) and
  square-integrable (`PadicField.TopologicalData.isSquareIntegrable_smoothContragredient`), so the
  nonvanishing theorem applies to the pair `(τ, τ̌')`.

This is the absence of poles of `L(s, τ × τ̌')` in `Re s > 0` for square-integrable `τ`, `τ'`
(Jacquet–Piatetski-Shapiro–Shalika 1983, (8.2)).

## The proof of `cyclicInductionDiscreteSeriesTempered_of_inputs`

Given the four statements and the data of the target (`τ` irreducible square-integrable of
`GL_m(E)` and an irreducible admissible `κ`-lift `π` of `τ` with intertwiner `A` and constant
`c`):

1. **A unitarizable generic lift.** `E` has characteristic zero (`charZero_of_algebra`).
   Statement 1 gives an irreducible admissible unitarizable generic `κ`-lift `π'` of `τ` on a
   carrier `V'` in universe `uV`, with intertwiner `A'` and constant `c'`.
2. **Uniqueness.** Statement 2, applied to `π'` and `π`, gives an isomorphism `π' ≅ π`.
3. **The L-identity.** Statement 3, applied to `π'`, gives `ψF`, `νF`, `ψE`, `νE`, `f` with
   `q_E = q_F^f`, and polynomials `P`, `Q_k` with `L(s, π' × π̌') = 1 / P(q_F^{-s})`,
   `L(s, τ × (τ ∘ σ₀^k)ˇ) = 1 / Q_k(q_E^{-s})` for `k < d`, and `P = ∏_{k < d} Q_k(X^f)`.
4. **No poles in `Re s > 0`.** Each `τ ∘ σ₀^k` is irreducible
   (`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`) and square-integrable
   (`isSquareIntegrable_comp_continuousMulEquiv_of` with `entrywiseAutContinuous`), so by
   `localFieldSquareIntegrablePair_eval_ne_zero` no `Q_k` vanishes in the open unit disk. Since
   `q_E > 1`, `f ≠ 0`; for `‖z‖ < 1` also `‖z^f‖ = ‖z‖^f < 1`, so
   `P(z) = ∏_k Q_k(z^f) ≠ 0`.
5. **Conclusion.** Statement 4, applied to `π'` with `ψF`, `νF`, `P`, makes `π'` tempered, and
   `isTemperedRep_iff_of_equiv` transfers temperedness along `π' ≅ π`.

## Relation to the source

Henniart–Herb prove Corollary 2 of 5.3 (printed pp. 151–152), that the `κ`-lift of a discrete
series is `κ`-discrete and in particular tempered, with the character identity of Proposition
3.11, the linear independence of the characters of essentially square-integrable representations
on the elliptic set (Proposition 5.2), Lemma 5.3, and Theorem 5.1 (a)(i) for unitarity.
Henniart–Lemaire (2010), 2.9 (printed p. 53), record the resulting temperedness. This module
follows a different route through Rankin–Selberg L-functions: it uses Theorem 5.1 (b)
(statement 3) in place of the character-theoretic argument, together with the existence of
unitarizable generic lifts from Theorem 8.1 (A)(i) (statement 1) and the uniqueness of lifts
(3.11, Corollary; statement 2). The unitarity and genericity of the lift are what make the
absence of poles with `Re s > 0` imply temperedness (statement 4); without unitarity the
implication fails.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Source ID `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page =
  printed page − 130). Proposition 3.11 and Corollary, printed pp. 144–146; 5.1–5.3, printed
  pp. 150–152; Theorem 8.1 (A)(i), printed p. 173.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`, SHA-256
  `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`. 2.9, printed p. 53.
- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464. Source ID `jpss-1983-rankin-selberg`, SHA-256
  `d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245`. Theorem (8.2), printed
  pp. 444–445.
