# Splitting the rank-two Gauss sum series by the order at a prime

A helper module for the proof of Kazhdan–Patterson, Proposition II.3.2 [1]
(`kpRankTwoGaussPrimeReduction`). It proves the identity of the bare sums behind the
proposition, `tsum_term_eq`. In the (unnumbered) proof on pp. 132–133 of [1] this is the
substitution \(c=\pi^kc_0\) and the splitting of the series by \(k\) (p. 132 and the top of
p. 133), the passage to representatives \(c_0\) for \(S\cup\{v\}\) using hypotheses (i) and (ii)
(middle of p. 133), and the final summation (end of p. 133), all without the common factor
\(L(1,\chi)\) of `kpGaussDirichletSeries`. Everything is in the namespace
`Langlands.KazhdanPatterson.KPRankTwoGaussPrime`.

## Statements

- `pow_mem_locallyNthPowers`: \(a^n\) lies in `kpGaussLocallyNthPowers S n` for every
  \(a\in K^\times\).
- `ordAt v C` is the order at \(v\) of the representative `C.out` of a modulus class, as a natural
  number. It equals `principalDivisor C.out v` when \(v\notin S\) (`principalDivisor_eq_ordAt`).
  The classes in the image of `classShift hπ hk` have order \(k\) (`ordAt_classShift`).
- `tsum_ite_eq_tsum_classShift`: under hypothesis (ii) of the proposition, summing \(f(C)\) over
  the classes of order \(k\) at \(v\) is summing \(f(\)`classShift hπ hk C'`\()\) over the classes
  \(C'\) for \(S\cup\{v\}\). The map is injective (`classShift_injective`) and its image is the set of
  classes of order \(k\) (`exists_classShift_eq`), so `Function.Injective.tsum_eq` applies.
- The next two results assume the prime and tame setting: \(K\) totally imaginary, \(v\notin S\),
  \(\pi\) with principal divisor \(v\) outside \(S\) and \(\pi\in R\), every place outside \(S\)
  tame, \(\varepsilon\) injective, \(\psi\) satisfying `IsKPRankTwoGaussAdditiveCharacter ψ S`
  (conductor \(\mathcal O_w\) at the finite places \(w\notin S\), p. 129 of [1]), \(X\in R\)
  with \(v(X)=\exp(-\ell)\), and a representative family \(T\). The conductor hypothesis is
  essential: for a character of smaller conductor the vanishing below can fail.
- `term_eq_zero`: if the order \(k\ge1\) of \(C\) at \(v\) satisfies \(k\le\ell\) with \(n\nmid k\),
  or \(k\ge\ell+2\), then the term at \(C\) is \(0\). Write the representative as \(\pi^kc_0\) and
  apply `gaussProd_pow_mul_eq_zero`.
- `term_eq_sum_ite`: every term equals the sum of its parts of order \(nj\)
  (\(0\le j\le\lfloor\ell/n\rfloor\)) and of order \(\ell+1\) at \(v\). If the term is nonzero, then by
  `term_eq_zero` its order is \(nj\le\ell\) for exactly one \(j\), or it is \(\ell+1\), and these cases
  exclude each other because \(n\lfloor\ell/n\rfloor\le\ell\). `sum_range_ite_mul_eq` evaluates the
  resulting finite sum.
- `valuation_core_le_one`: `core v n π C.out` is integral outside \(S\cup\{v\}\).

## The identity of sums

`tsum_term_eq` assumes the setting of the proposition at the level of terms: \(K\) totally
imaginary, \(v\notin S\), \(\pi\)
with principal divisor \(v\) outside \(S\) and \(\pi\in R\), tame places outside \(S\), injective
\(\varepsilon\), the conditions `IsKPRankTwoGaussAdditiveCharacter ψ S`, hypothesis (ii),
\(X\in R\) with \(v(X)=\exp(-\ell)\), \(\pi^{\ell+1}\in\)`kpGaussLocallyNthPowers S n`,
characters \(\varphi,\varphi'\) with a common Hecke extension, and summability of the norms of the
terms. For numerators \(X_1,X_2\) in the ring of \(S\cup\{v\}\)-integers with \(X_1=X\) and
\(X_2=X\pi^{\,n-2(\ell+1)}\), and for all representative families \(T,T_1,T_2\), it gives
\[\sum_C f(C)=\Bigl(\sum_{j=0}^{\lfloor\ell/n\rfloor}\Phi_{nj}\,z^j\Bigr)\sum_{C'}f_1(C')
 + q^\ell\,G\,z'\sum_{C'}f_2(C').\]
Here \(f,f_1,f_2\) are the terms `kpGaussDirichletTerm` of the three series, \(\Phi_0=1\),
\(\Phi_k=q^k-q^{k-1}\), \(z=\varphi(\pi^n)\), \(z'=\varphi(\pi^{\ell+1})\), and \(G\) is
`gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ (X / π ^ ℓ) π v`.

The proof:

1. Rewrite each term by `term_eq_sum_ite`. Split the sum over \(C\) into a finite sum of sums
   (`Summable.tsum_add`, `Summable.tsum_finsetSum`). Each part is summable, being dominated by the
   norms of the terms (`Summable.of_norm_bounded`).
2. Reindex the part of order \(nj\) and the part of order \(\ell+1\) by
   `tsum_ite_eq_tsum_classShift`.
3. For \(k=nj\): by `term_classShift`, `gaussProd_pow_mul_of_dvd` (with \(c_0=\)`core C'.out`,
   \(v(c_0)=1\) by `valuation_core`) and `term_insert` with numerator \(X_1\), the term at
   `classShift C'` is \(\Phi_{nj}\,\varphi(\pi^{nj})\,f_1(C')\). Also
   \(\varphi(\pi^{nj})=z^j\), because `onDiagonalHom` is a homomorphism.
4. For \(k=\ell+1\): by `term_classShift`, `gaussProd_pow_mul_critical` (with
   `valuation_core_le_one` and `core_mem_kpGaussLocallyNthPowers`) and `term_insert` with
   numerator \(X_2\), the term at `classShift C'` is \(q^\ell G z' f_2(C')\).
5. Pull the constants out of the sums (`tsum_mul_left`, `Finset.sum_mul`).

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–133.
