# Modulus classes before and after adjoining a place

A helper module for the proof of Kazhdan–Patterson, Proposition II.3.2 [1]
(`kpRankTwoGaussPrimeReduction`). The Gauss sum series `kpGaussDirichletSeries` sums
`kpGaussDirichletTerm` over `KPGaussModulusClass K S n`. These are the moduli \(c\) (nonzero
\(S\)-integers in `kpGaussLocallyNthPowers S n`) modulo the subgroup `kpGaussModulusUnits S n`
of \(S\)-units. This module relates the classes for \(S\) of order \(k\) at a place \(v\notin S\) to the
classes for \(S\cup\{v\}\). It also relates the terms of the two series. In the (unnumbered) proof
on pp. 132–133 of [1] this is the passage, in the middle of p. 133, from the moduli \(c_0\) for
\(S\) to representatives for \(S\cup\{v\}\), using hypotheses (i) and (ii). Everything is in the namespace
`Langlands.KazhdanPatterson.KPRankTwoGaussPrime`.

## Divisors

`principalDivisor_pow_apply`, `principalDivisor_zpow_apply`, `principalDivisor_inv_apply` and
`principalDivisor_mul_apply` evaluate `principalDivisor` at a place.
`valuation_eq_one_iff_principalDivisor` and `mem_integer_iff_principalDivisor` (\(a\in R\) iff
\(\operatorname{ord}_w a\ge0\) for all \(w\notin S\)) translate valuations into divisors.
`valuation_sUnit` and `principalDivisor_sUnit` say that units of \(R\) have order \(0\) outside \(S\).

## Classes and terms

- `exists_sUnit_of_mk_eq`: two moduli in one class differ by an element of
  `kpGaussModulusUnits S n`. So they have the same divisor outside \(S\)
  (`principalDivisor_eq_of_mk_eq`, `principalDivisor_out_mk`). Conversely, moduli with the same
  divisor outside \(S\) lie in one class (`mk_eq_of_principalDivisor_eq`, from
  `KPRankTwoGaussSummability.class_eq_of_modulusDivisor_eq`).
- `onDiagonal_mul`, `onDiagonal_one`, `onDiagonalHom`: `φ.onDiagonal` is a homomorphism on
  `kpGaussLocallyNthPowers S n`. `onDiagonal_mul_sUnit`: it is unchanged by a factor from
  `kpGaussModulusUnits S n`, by the field `trivial_on_units` of `KPGaussSeriesCharacter`.
- The next two results assume that \(K\) is totally imaginary, every place outside \(S\) is
  tame, and \(\psi\) satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S` (conductor
  \(\mathcal O_w\) at the finite places \(w\notin S\), p. 129 of [1]). They combine two results
  with different scopes. `kpRestrictedGaussSum_eq_gaussProd` (module
  `KPRankTwoGaussPrimeGlobalSums`) converts the restricted Gauss sum of an \(S\)-integral
  numerator and a nonzero \(S\)-integral modulus into the product `gaussProd` of finite local
  sums; it holds over any number field, given the tameness, the condition on \(\psi\) and a
  representative set. `kpRankTwoGaussSumWellDefined` supplies the invariance of the restricted
  sum under the prescribed \(S\)-units `kpGaussModulusUnits S n` (the change of cofactor in the
  middle of p. 133 of [1]); this is where \(K\) totally imaginary is used.
- `gaussProd_mul_sUnit`: for an \(S\)-integral numerator \(X\in R\) and a modulus
  \(c\in K^\times\) that lies in \(R\) (so \(c\ne0\) is an \(S\)-integer), `gaussProd hζ S ε ψ X c`
  is unchanged when \(c\) is multiplied by an element of `kpGaussModulusUnits S n`. The proof
  applies `kpRankTwoGaussSumWellDefined` to the restricted sums of \(c\) and of the product and
  converts both with `kpRestrictedGaussSum_eq_gaussProd`. (The function `gaussProd` itself is
  defined for any \(X\in K\) and \(c\in K^\times\); the invariance is proved only in this
  integral setting.)
- `kpGaussDirichletTerm_eq_of_mk_eq`: for any modulus \(c\) in the class \(C\),
  `kpGaussDirichletTerm hζ ε ψ X φ T C` = `gaussProd hζ S ε ψ X c * φ.onDiagonal c`. It uses
  `kpRestrictedGaussSum_eq_gaussProd` for the representative `C.out` and `gaussProd_mul_sUnit`
  to pass from `C.out` to \(c\).

## The class map

Let \(\pi\in K^\times\) have principal divisor \(v\) outside \(S\), with \(v\notin S\).

- `kpGaussLocallyNthPowers_insert_le`, `mem_unitsPowIn_of_mem_insert`,
  `mem_kpGaussLocallyNthPowers_insert`: being an \(n\)-th power at \(S\cup\{v\}\) and at infinity
  means being one at \(S\), at infinity, and at \(v\).
  `dvd_principalDivisor_of_mem_unitsPowIn`: an \(n\)-th power at \(w\) has order divisible by \(n\)
  at \(w\).
- `primeUnit hπ`: \(\pi\) as a unit of the ring of \(S\cup\{v\}\)-integers.
- `core v n π c` is \(c\,\pi^{-n\lfloor\operatorname{ord}_v c/n\rfloor}\). For a modulus \(c\) at
  \(S\cup\{v\}\), \(n\mid\operatorname{ord}_v c\), so `core` has order \(0\) at \(v\), and at every
  place \(w\notin S\cup\{v\}\) its order agrees with that of \(c\) (`principalDivisor_core`, which
  is stated for \(w\notin S\); `valuation_core`). At places of \(S\) the orders can differ, since
  \(\pi\) may have nonzero order there. It differs from \(c\) by an
  element of `kpGaussModulusUnits (insert v S) n` (`core_eq_mul_sUnit`), and it lies in
  `kpGaussLocallyNthPowers (insert v S) n` (`core_mem_kpGaussLocallyNthPowers`).
- `shiftMod hπ hk c` is the modulus \(\pi^k\,\)`core`\((c)\) for \(S\), given
  \(\pi^k\in\)`kpGaussLocallyNthPowers S n`. Its divisor outside \(S\) is \(k\) at \(v\) and that
  of \(c\) elsewhere (`principalDivisor_shift`). `classShift hπ hk` maps
  `KPGaussModulusClass K (insert v S) n` to `KPGaussModulusClass K S n` through
  `Quotient.out` and `shiftMod`.
- `principalDivisor_classShift`: the image classes have order \(k\) at \(v\).
  `classShift_injective`: the map is injective, by `mk_eq_of_principalDivisor_eq`.
- `exists_classShift_eq` uses hypothesis (ii) of Proposition II.3.2: every
  \(a\in\mathcal O_v^\times\) is \(u\,b^{-n}\) with \(u\in\)`kpGaussModulusUnits S n` and
  \(b\in\mathcal O_v^\times\). Under it, every class \(C\) for \(S\) of order \(k\) at \(v\) is in the
  image. Write \(c_0=\pi^{-k}c\) for the representative \(c\) of \(C\), so \(v(c_0)=1\). Choose
  \(u\) for the image of \(c_0\) in \(\mathcal O_v^\times\). Then \(c'=c_0u^{-1}\) is an \(n\)-th power at
  \(v\), so \(c'\) is a modulus for \(S\cup\{v\}\), and \(\pi^k\,\)`core`\((c')\) has the divisor of
  \(c\) outside \(S\).

## Terms of the two series

Let \(\varphi\) and \(\varphi'\) be the characters for \(S\) and \(S\cup\{v\}\), with a common Hecke
extension \(\chi\) (`IsHeckeExtension`).

- `localCharacter_eq_prod`: if \(x\) has \(n\)-th roots \(a_w\) at \(S\) and \(b_w\) at infinity,
  then \(\varphi(x)=\prod_{w\in S}\chi_w(a_w)\prod_{w\mid\infty}\chi_w(b_w)\). This is the second
  clause of `IsHeckeExtension`.
- `prod_coe_sort_insert` splits a product over the subtype of `insert v S`, and
  `Langlands.Global.HeckeCharacter.mem_units_of_valued_eq_one` recognizes the units of \(\mathcal O_v\).
- `onDiagonal_insert`: if \(a\) lies in `kpGaussLocallyNthPowers (insert v S) n` and
  \(v(a)=1\), then \(\varphi'(a)=\varphi(a)\). The extra factor \(\chi_v(r_v)\) for an \(n\)-th root
  \(r_v\) of \(a\) at \(v\) is \(1\): \(r_v\) is a unit (`valued_eq_one_of_pow_eq_one`), and \(\chi\) is
  unramified at \(v\notin S\) by the first clause of `IsHeckeExtension`.
- `term_classShift` (for \(K\) totally imaginary, every place outside \(S\) tame, and
  `IsKPRankTwoGaussAdditiveCharacter ψ S`): the term of the series for \(S\) at
  `classShift hπ hk C` is
  `gaussProd hζ S ε ψ X (π ^ k * core C.out)` times \(\varphi(\pi^k)\,\varphi(\)`core C.out`\()\).
- `term_insert` (for \(K\) totally imaginary, \(v\notin S\), every place outside \(S\cup\{v\}\)
  tame, and `IsKPRankTwoGaussAdditiveCharacter ψ (insert v S)`): the term of the series for
  \(S\cup\{v\}\) at \(C\) (any numerator in the ring of
  \(S\cup\{v\}\)-integers) is `gaussProd hζ (insert v S) ε ψ X (core C.out)` times
  \(\varphi(\)`core C.out`\()\). It uses `core_eq_mul_sUnit`, the invariance lemmas, and
  `onDiagonal_insert`.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–133.
