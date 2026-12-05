# The comparison word on a Kazhdan–Patterson cuspidal line

This module builds the comparison word of the uniqueness argument for the positive reducibility point. It derives the profile bound for its socle from the two reducibility hypotheses. The covers are the Kazhdan–Patterson covers `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` twisted by `determinantTwist H c`, with local splittings `D s`.

## Labels

- `reducibilityComparisonWord_injective`: for \(k < a\), the labels \(a, k, \dots, 1, 0\) of `reducibilityComparisonWord k a` are pairwise distinct.
- `reducibilityComparisonWord_of_ne_zero`: away from the first position, the label at position \(i\) is \(k + 1 - i\).

## The family and its scalars

- `comparisonWordFamily ρ s k a` (definition): the family \(i \mapsto \rho\nu^{s x_i}\), where \(x_i\) are the labels and \(\rho\nu^t\) is `kpLineTwist t ρ` (module `KPDescendingPairReducibility`).
- `kpLineTwist_representation`: the twist \(\rho\nu^t\) acts by \(g \mapsto \lvert\det g\rvert^t \rho(g)\), with the normalized absolute value of the determinant of the projection of \(g\).
- `exists_coverScalarPower_scalar`: on an irreducible genuine \(\rho\), the \(n\)-th power `coverScalarPower _ n a` of a lifted scalar, which is central (`coverScalarPower_mem_center`), acts by a nonzero scalar \(z_0\). This comes from the central character of `exists_centralCharacter_of_irreducible_localCover`.
- `comparisonWordFamily_coverScalarPower`: on the factor \(i\) it acts by \(\lvert a^{nr}\rvert^{s x_i} z_0\), since its projection is the scalar \(a^n\), with determinant \(a^{nr}\).
- `comparisonWordScalar_injective`: these scalars are pairwise distinct when \(k < a\), \(s \neq 0\), \(z_0 \neq 0\) and the base lies strictly between \(0\) and \(1\). Taking logarithms reduces this to the injectivity of the labels.

## Reducible pairs

- `comparisonWordFamily_hasReducible_adjacent`: assume some metaplectic tensor product of \((\rho, \rho\nu^s)\) on the shape \((r, r)\) has reducible normalized induction. Then for \(1 \le p \le k\), some metaplectic tensor product of the consecutive factors `(lam p, lam (p+1))` = \((\rho\nu^{s(k-p)+s}, \rho\nu^{s(k-p)})\), on the uniform two-block shape, has reducible normalized induction. This combines `hasReducibleTensorInduction_descending` with \(x = s(k-p)\) and `HasReducibleTensorInduction.uniformTwo_of_twoBlocks`.
- `comparisonWordFamily_hasReducible_pair`: likewise, if the product \((\rho, \rho\nu^{s'})\) is reducible and \(s' = s a\), then so is the pair \((\rho\nu^{s a}, \rho\nu^0)\) = `(lam 0, lam (k+1))`. The pair is read through `reducibilityComparisonReorder k`, which sends \(k\) to \(0\) and fixes \(k + 1\); here \(x = 0\).

## The socle

`comparisonWordFamily_exists_socle`: let \(\rho\) be irreducible and quasicuspidal, \(0 < s\), \(k < a\) and \(s' = s a\). Suppose some metaplectic tensor products of \((\rho, \rho\nu^s)\) and of \((\rho, \rho\nu^{s'})\) on the shape \((r, r)\) have reducible normalized induction. Let \(b\) be a unit with \(\lvert b\rvert < 1\), and \(\tau\) any metaplectic tensor product of the comparison word on the uniform covered Levi with \(k + 2\) blocks, for any comparison and central character; let \(A\) be its pullback along `kpShapeLeviEquiv`. Then there are a central character \(\chi\) of \(A\) and an irreducible socle \(V\) of the normalized induction of \(A\) to the whole cover such that:

- \(\chi\) is regular;
- the induction has finite length;
- every Jacquet profile of \(V\) is a comparison shuffle (`IsReducibilityComparisonShuffle`).

The proof applies `exists_socle_isReducibilityComparisonShuffle` (module `KPComparisonWordSocle`). The factors are irreducible and quasicuspidal (`kpRealPowerTwist_isIrreducible_iff`, `isKPQuasicuspidal_realPowerTwist_iff`) and have central characters. Their scalars at the \(n\)-th power of the lifted \(b\) are distinct by the injectivity statement, with base \(\lvert b^{nr}\rvert = \lvert b\rvert^{nr} \in (0,1)\). The reducibility hypotheses are the two statements of the previous section.

This is the setting of the proof of Lapid and Mínguez, Appendix A, Lemma A.3, as followed by Kaplan, Lapid and Zou (§7.1, after Proposition 7.2). It applies to two positive reducibility points \(s < s'\) with \(a = s'/s\) and \(k < a \le k + 1\). The conclusion is the bound of the minimal Jacquet module of the socle \(\sigma\) of \(\rho\nu^{s'} \times \rho\nu^{sk} \times \dots \times \rho\) by the words \(\varrho_i\).
