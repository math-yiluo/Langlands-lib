# Kazhdan–Patterson, Proposition II.3.2: adjoining a prime to the set of places

`kpRankTwoGaussPrimeReduction` proves `KPRankTwoGaussPrimeReductionStatement`, Proposition
II.3.2 of Kazhdan–Patterson [1] in the half-plane of absolute convergence
\(\sigma(\varphi)>3/2\). The Markdown page of the statement explains the statement and how it
encodes the source.

## Setting

\(K\) is a totally imaginary number field with a primitive \(n\)-th root of unity. Every finite
place outside \(S\) is tame for \(n\), and the ring \(R\) of \(S\)-integers is principal.
\(\varepsilon\) is injective, \(\psi\) satisfies `IsKPRankTwoGaussAdditiveCharacter ψ S`,
\(v\notin S\), and \(\pi\in R\) has principal divisor \(v\) outside \(S\). Hypothesis (ii)
holds: every \(a\in\mathcal O_v^\times\) is an element of `kpGaussModulusUnits S n` times an
\(n\)-th power. \(X\in R\) is nonzero with \(\ell=\operatorname{ord}_v X\) and \(X_0=X/\pi^\ell\).
Hypothesis (i) holds: \(\pi^{\ell+1}\in\)`kpGaussLocallyNthPowers S n`. The characters
\(\varphi\) (for \(S\)) and \(\varphi'\) (for \(S'=S\cup\{v\}\)) have a common Hecke extension
\(\chi\), and \(\varphi\) has absolute exponent \(\sigma>3/2\).

## Proof

The proof is in the module `KPRankTwoGaussPrimeReductionProof`, on top of seven helper
modules. Each has its own page:

- `KPRankTwoGaussPrimeUnitSums`: sums over the units of the \(S\)-integers modulo the ideal
  `valIdeal` of elements with \(w(x)\le\exp(-k)\), and their rules;
- `KPRankTwoGaussPrimeLocalTerms`: the local factors as functions on \(K\);
- `KPRankTwoGaussPrimeLocalSums`: the local Gauss sums for the modulus \(\pi^kc_0\) at \(v\) and
  at the other places (the evaluation of the local factor at \(\pi\) on p. 133 of [1], and the
  local part of the twisted multiplicativity on p. 132);
- `KPRankTwoGaussPrimeResidueSymbol`: a unit whose local symbol with \(\pi\) has order \(n\);
- `KPRankTwoGaussPrimeGlobalSums`: the restricted Gauss sum modulo \(\pi^kc_0\), with the
  reciprocity calculation at the bottom of p. 132 and the evaluation on p. 133;
- `KPRankTwoGaussPrimeClasses`: the map from classes for \(S'\) to classes for \(S\) of order \(k\)
  at \(v\), and the comparison of terms (the change of representatives \(c_0\) in the middle of
  p. 133);
- `KPRankTwoGaussPrimeSeries`: the identity of the bare sums, `tsum_term_eq` (the splitting by
  \(k\) at the top of p. 133 and the final summation at the end of p. 133).

The proof on pp. 132–133 of [1] is not divided into numbered steps; the steps below are those of
the Lean proof.

The final theorem assembles these pieces.

1. \(v(X)=\exp(-\ell)\) (`valuation_eq_exp_toNat`). \(X_0\) is an \(S\)-integer, by its divisor:
   \(\operatorname{ord}_vX_0=0\) and \(\operatorname{ord}_wX_0=\operatorname{ord}_wX\) at the
   other places outside \(S\).
2. The numerators at \(S'\) are \(X_1=X\) and \(X_2=X_0\pi^{n-\ell-2}\). Both are
   \(S'\)-integers because \(\pi\) is a unit outside \(S'\), and \(X_2=X\pi^{\,n-2(\ell+1)}\).
3. The norms of the terms of the series at \(S\) are summable by the third conjunct of
   `kpRankTwoGaussDirichletConvergence`. This is the only use of \(\sigma>3/2\).
4. `tsum_term_eq` gives the identity of the bare sums. Its prime factor is
   \(G=\)`gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ X₀ π v`.
5. The restricted Gauss sum `kpRestrictedGaussSum hζ (ε ^ (ℓ + 1)) ψ S X₀ p _ P` modulo
   \(p=\pi\) equals `gaussProd` (`kpRestrictedGaussSum_eq_gaussProd`). The divisor places of
   \(\pi\) outside \(S\) are \(\{v\}\), so `gaussProd` is \(G\). Hence the result holds for every
   representative set \(P\).
6. `kpGaussDirichletSeries` is the sum of the terms times the common factor
   `kpGaussFiniteHeckeLFunction χ 1`, the same for the three series because \(\chi\) is common.
   Multiplying the identity of step 4 by it gives the statement. The finite sum in step 4 is
   `kpGaussPrimeReductionCoefficient q n ℓ z`, since \(nj=0\) exactly when \(j=0\).

Where the main hypotheses enter:

- Injectivity of \(\varepsilon\) makes the classes of order \(k\le\ell\) with \(n\nmid k\) contribute
  zero.
- The conductor condition on \(\psi\) (`IsKPRankTwoGaussAdditiveCharacter ψ S`) does the same
  for \(k\ge\ell+2\). It also makes the phase trivial for \(k\le\ell\). When moreover \(n\mid k\),
  the residue character \(\varepsilon((\pi,d)_v^k)\) is trivial as well, so the local sum at \(v\)
  is \(\Phi(\pi^k)\) in that case. The conductor condition also gives the local constancy behind
  every substitution in the local sums.
- Hypothesis (ii) makes the class map onto the classes of order \(k\).
- Hypothesis (i) makes the class map exist for \(k=\ell+1\).
- The common Hecke extension compares \(\varphi'\) with \(\varphi\) on `core`
  (`onDiagonal_insert`), and it gives the common \(L\)-factor.
- The principal-ideal-ring hypothesis enters through `kpRankTwoGaussDirichletConvergence`.
- The tameness of the places outside \(S\), and the hypothesis that \(K\) is totally imaginary,
  enter through `kpRankTwoGaussSumWellDefined` and the local computations.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, Proposition II.3.2 and its proof on pp. 132–133.
[Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
