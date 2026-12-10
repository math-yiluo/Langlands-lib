# A unit whose local symbol with a uniformizer has order \(n\)

A helper module for the proof of Kazhdan–Patterson, Proposition II.3.2 [1]
(`kpRankTwoGaussPrimeReduction`). The Gauss sum modulo \(\pi^k\) vanishes for \(k\le\ell\) with
\(n\nmid k\): this is the case "otherwise" (value \(0\)) in the evaluation of the local factor
\(g(\varepsilon_1,\pi^\ell X_0,\pi^k)\) on p. 133 of [1]. This needs a \(v\)-adic unit \(a\) such that
\(\varepsilon((\pi,a)_v^k)\ne1\). With \(\varepsilon\) injective, it suffices that \((\pi,a)_v\) has
order exactly \(n\): the residue symbol of a generator of the residue units. This module proves
that such a unit exists. Everything is in the namespace
`Langlands.KazhdanPatterson.KPRankTwoGaussPrime`.

## Completions of \(K\)

For a finite place \(v\), the completion \(F_v\) of \(K\) carries the normalized valuation
`discreteLocalValuation`.

- `discreteLocalValuation_algebraMap_le_iff` and `discreteLocalValuation_algebraMap_lt_iff`
  compare it on elements of \(K\) with `v.valuation K`.
  `discreteLocalValuation_le_iff_norm_le` and `discreteLocalValuation_lt_iff_norm_lt` compare it
  with the norm.
- `exists_algebraMap_sub_lt`: elements of \(K\) approximate every element of \(F_v\) to any
  nonzero precision (`denseRange_algebraMap_finitePlaceCompletion`).
- `discreteLocalValuation_algebraMap_of_valuation_eq`: an element \(\pi\in K\) with
  \(v(\pi)=\exp(-1)\) is a uniformizer of \(F_v\).

## Nonarchimedean local fields

Let \(F\) be a nonarchimedean local field whose residue characteristic does not divide \(n\), and
let \(F\) contain a primitive \(n\)-th root of unity.

- `discreteLocalValuation_integerUnitsMap`: units of \(\mathcal O_F\) have valuation \(1\).
- `hilbertNormResidue_of_sub_lt`: let \(x\in\mathcal O_F^\times\), let \(y\in F^\times\) be
  congruent to \(x\) modulo the maximal ideal, and let \(z\) have valuation order \(1\). Then the
  tame Hilbert symbol `hilbertNormResidue hζ y z` is the residue power
  `tameResiduePower` of \(\bar x^{-1}\).
- `exists_tameResiduePower_pow_eq_one_imp_dvd`: some unit \(x\) has residue power of order
  exactly \(n\). Take \(x\) lifting a generator of the cyclic group \(k_F^\times\).

## The witness

`exists_localPairing_pow_eq_one_imp_dvd hζ v hv π hπ`: at a tame finite place \(v\), for
\(\pi\in K^\times\) with \(v(\pi)=\exp(-1)\), there is \(a\in K^\times\) with \(v(a)=1\) such that
\((\pi,a)_v^k=1\) only when \(n\mid k\). Here \((\cdot,\cdot)_v\) is `localPairing`, the
Kazhdan–Patterson pairing of module `KPRankTwoGaussPrimeLocalTerms`. The proof approximates the
unit \(x\) of `exists_tameResiduePower_pow_eq_one_imp_dvd` (in \(F_v\)) by an element \(a\in K\).
By the definition of `WeilHilbertSymbol.kpNumberFieldPlacePairing` through
`finitePlaceSteinbergSymbol`, the pairing \((\pi,a)_v\) is the image of
`hilbertNormResidue` \((a,\pi)\). By `hilbertNormResidue_of_sub_lt` that is the residue power of
\(\bar x^{-1}\), which has order \(n\).

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–133.
