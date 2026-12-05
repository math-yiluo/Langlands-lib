# The non-integer ratio of two positive reducibility points

Let \(\rho\) be an irreducible quasicuspidal genuine representation of the Kazhdan–Patterson cover of \(\mathrm{GL}_r\), \(r > 0\), and write \(\rho\nu^x\) for its real determinant twist `kpLineTwist x ρ`. This module proves that the ratio of two positive reducibility points of \(\rho\) cannot lie strictly between two consecutive positive integers.

## Definitions

- `IsKPPositiveReducibilityPoint h ρ s` (definition): \(s > 0\), and some metaplectic tensor product of \((\rho, \rho\nu^s)\) on the shape \((r, r)\) has reducible normalized induction (`HasReducibleTensorInduction`, module `KPTwoBlocksUniformTransport`).

## Prefix norms on comparison shuffles

`prod_reducibilityComparisonCenteredNorm_prefix_lt_one`: let \(k < a < k + 1\), \(0 < b < 1\), and let \(e\) be a comparison shuffle (`IsReducibilityComparisonShuffle`). For \(0 < j < k + 2\), the product over the first \(j\) positions \(p\) of the centered norms \(b^{x_{e(p)} - \bar x}\) is below one. Here \(x = [a, k, \dots, 1, 0]\) is the comparison word and \(\bar x\) its mean. The product is \(b\) raised to the sum of the centered labels over that prefix. The sum is positive by `sum_reducibilityComparisonWord_centered_prefix_pos`, and is reindexed from `Fin j` to the positions below \(j\).

## The non-integer branch

`false_of_nonInteger_reducibility_ratio`: if \(k\) is a positive integer with \(k < a < k + 1\), then \(s\) and \(sa\) are not both positive reducibility points of \(\rho\). The proof assembles the following steps.

1. **Centering.** `exists_kpLineTwist_centralCharacter_norm` gives a twist \(\rho_0 = \rho\nu^t\) with a central character \(\chi_0\) of norm \(\lvert\det\rvert^{-s\bar x}\). The twist \(\rho_0\) is again irreducible and quasicuspidal. By `hasReducibleTensorInduction_shift`, \(s\) and \(sa\) are positive reducibility points of \(\rho_0\) in the form \((\rho_0, \rho_0\nu^{s})\) and \((\rho_0, \rho_0\nu^{sa})\).
2. **The comparison word.** `exists_comparisonWordFamily_tensor` gives a metaplectic tensor realization \(\tau\) of the word \(\rho_0\nu^{s x_i}\) on the uniform covered Levi with \(k + 2\) blocks, for the Hilbert-symbol comparison. `comparisonWordFamily_exists_socle`, with the uniformizer \(\varpi\) (`residueNormalizedAbsoluteValue_uniformizerUnit_lt_one`), gives a regular central character \(\chi\) of the transport \(A\) of \(\tau\) and the irreducible socle \(V\) of the induction of \(A\). Every Jacquet profile of \(V\) is a comparison shuffle.
3. **Scalars.** The ambient central character of \(\tau\) is unitary (`comparisonWordFamily_tensor_norm_character_eq_one`). The \(n\)-th power of the lifted uniformizer acts on block \(i\) of \(\tau\) by a scalar of norm \(b^{x_i - \bar x}\), with \(b = \lvert\varpi^{nr}\rvert^s \in (0, 1)\) (`comparisonWordFamily_coverScalarPower_centeredNorm` and `IsGenuineMetaplecticTensorProduct.blockScalarPower_action`). The transport \(A\) is cuspidal (`isKPStandardCuspidal_pullback_of_tensor'`).
4. **Unitarizability.** By the prefix-norm lemma, `exists_isUnitarizable_of_profileNorms_of_standardCuspidal` (module `KPUnitarizableSocleCuspidal`) applies. It uses the covered Casselman criterion and gives an irreducible, admissible, unitarizable genuine representation \(\pi\) of the cover whose transport to the covered Levi of the full root set is isomorphic to \(V\).
5. **Non-unitarizability.** \(\pi\) is nonzero. Its transport embeds in the induction of \(A\), and its Jacquet profiles are those of \(V\) (`HasKPUniformProfile.of_iso`), hence comparison shuffles. So `kp_not_isUnitarizable_of_comparisonShuffleProfiles` (module `KPComparisonProfileObstruction`) shows that \(\pi\) is not unitarizable, a contradiction.

This is the non-integer case \(n < a < n + 1\) of the proof of Lapid and Mínguez, Appendix A, Lemma A.3 (manuscript pp. 46–47). There the socle \(\sigma\) of \(\rho\nu^a \times \rho\nu^n \times \dots \times \rho\) is square-integrable by Casselman's criterion and unitarizable, and the opposite Jacquet module contradicts \(n < a < n+1\). Kaplan, Lapid and Zou, §7.1 (printed p. 1082), follow it for Kazhdan–Patterson covers.
