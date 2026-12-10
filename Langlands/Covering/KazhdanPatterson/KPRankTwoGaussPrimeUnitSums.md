# Sums over the units modulo a prime power of the ring of \(S\)-integers

This module is the first of the helper modules for the proof of Kazhdan–Patterson,
Proposition II.3.2 [1] (`kpRankTwoGaussPrimeReduction` in
`KPRankTwoGaussPrimeReductionProof`). It sets up the sums over the units of \(R\) modulo the
ideal `valIdeal` described below, in which the local Gauss sums of
`KPRankTwoGaussSumFactorization` are written. Here \(R=\mathcal O_{K,S}\) is the ring of
\(S\)-integers, \(w\notin S\) is a finite place and \(\mathfrak p_w\) is the prime of the ring of
integers \(\mathcal O_K\) at \(w\). Everything is in the namespace
`Langlands.KazhdanPatterson.KPRankTwoGaussPrime`.

## The ideals and quotients

- `valIdeal S w hw k` is the ideal of \(x\in R\) with \(w(x)\le \exp(-k)\). It is the inverse
  image, under the map from \(R\) to the completion \(K_w\), of the \(k\)-th power of the maximal
  ideal of the valuation ring of \(K_w\). Mathematically it is the extension
  \(\mathfrak p_w^kR\) of \(\mathfrak p_w^k\) to \(R\), which can be larger than
  \(\mathfrak p_w^k\cap R\) (for \(R=\mathbf Z[1/3]\), \(\mathfrak p_w=(2)\), \(k=1\), it contains
  \(2/3\)). This standard description is neither stated nor used here; the module works with the
  valuation condition only. Here \(\mathfrak p_w\) is `w.asIdeal`. `localIdeal_eq_valIdeal` identifies
  the ideal `localIdeal c w` of `KPRankTwoGaussSumFactorization` with `valIdeal` at the level
  `localOrder c w`.
- `integerMap S w hw k` is the reduction \(\mathcal O_K/\mathfrak p_w^k\to R/\)`valIdeal`, and
  `integerMap_bijective` shows it is bijective. Injectivity is the definition of the ideals.
  Surjectivity is strong approximation at one place (`exists_integer_near`). Hence
  `card_valQuotient`: the quotient has \(q_w^k\) elements, \(q_w\) being the absolute norm of
  \(\mathfrak p_w\).
- `isUnit_mk_iff` (for \(k\ge1\)): the class of \(x\in R\) is a unit if and only if \(w(x)=1\).
  `valuation_residueLift`: the chosen lifts `residueLift` of unit classes are \(w\)-adic units.

## Unit sums

`unitSum S w hw k F` is the sum of a function \(F\colon K\to\mathbf C\) over the lifts
`residueLift y` of the units \(y\) of \(R/\)`valIdeal S w hw k` (a `finsum` over the subtype of
units). `IsLocallyConstantAt w k F` says that \(F(d)=F(e)\) whenever \(e\) is a \(w\)-adic unit and
\(w(d-e)\le\exp(-k)\). Proved rules:

- `unitSum_congr` (\(k\ge1\)): two functions that agree on the \(w\)-adic units have the same sum.
- `unitSum_mul_left`, and `unitSum_eq_zero_of_mul`: a sum equal to \(z\) times itself with
  \(z\ne1\) vanishes.
- The next three rules hold for \(k\ge1\) and a function \(F\) with `IsLocallyConstantAt w k F`;
  they fail for arbitrary \(F\), whose sum depends on the chosen lifts. In each case the
  substitution permutes the unit classes, and local constancy identifies the value of \(F\) at the
  substituted point with its value at the chosen lift of the image class.
  - `unitSum_comp_mul`: the substitution \(d\mapsto ad\) by a \(w\)-adic unit \(a\) leaves the sum
    unchanged.
  - `unitSum_comp_add`: so does the translation \(d\mapsto d+t\) by an \(S\)-integer \(t\) with
    \(w(t)<1\).
  - `unitSum_eq_of_subset`: the sum is the same whether the classes are taken in the ring of
    \(S\)-integers or of \(S'\)-integers, for \(S\subseteq S'\) and \(w\notin S'\). Both quotients
    are identified with \(\mathcal O_K/\mathfrak p_w^k\).
- Level reduction. For \(j\le k\), `levelMap` maps level \(k\) onto level \(j\)
  (`levelMap_surjective`). For \(j\ge1\) it preserves and reflects units
  (`isUnit_levelMap_iff`), and each fibre has \(q_w^{k-j}\) elements (`card_levelMap_fiber`).
  Therefore `unitSum_of_locallyConstant_le`: if \(F\) is locally constant at level \(j\ge1\), its
  sum at level \(k\) is \(q_w^{k-j}\) times its sum at level \(j\).
- `unitSum_one`: for \(k\ge1\) the sum of the constant \(1\) is \(q_w^k-q_w^{k-1}\), the number of
  units. `card_units_level_one` counts the \(q_w-1\) units of the residue field.

The auxiliary lemmas `lt_exp_iff_le_exp_sub_one` (\(\gamma<\exp a\iff\gamma\le\exp(a-1)\)) and
`exp_neg_lt_one` are elementary facts about `WithZero.exp` in `ℤᵐ⁰`.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–133.
