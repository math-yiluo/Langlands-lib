# The restricted Legendre symbol and Gauss sum

In §II.3 of *Metaplectic forms*, Kazhdan and Patterson take \(K\) totally imaginary with \(\mu_n\subset K\). They use an integral modulus ideal \(\mathfrak A\) whose support \(S=S(\mathfrak A)\) contains the primes above \(n\). They assume \(1+\mathfrak A\mathcal O_v\subset K_v^{\times n}\) for \(v\in S\) and that the ring \(R=\mathcal O_{K,S}\) of \(S\)-integers is a principal ideal domain. For \(c,d\in R\) relatively prime and nonzero, `kpRestrictedLegendreSymbol` is the product

\[
\left(\frac d c\right)_{\mathfrak A}
  =\prod_{\substack{v\notin S\\\operatorname{ord}_v(c)>0}}(c,d)_v .
\]

The positive coefficients of `principalDivisor c` select the places in the product. The factors use `WeilHilbertSymbol.kpNumberFieldPlacePairing`, with values in \(\mu_n(K)\). The pairing follows the convention of Kazhdan and Patterson, which is inverse to the arithmetic Hilbert symbol.

In the source, \(X\in R\) and \(\psi=e_0\) is a continuous nontrivial additive character of \(\mathbb A_K\) that is trivial on the diagonal copy of \(K\) and has local conductor \(\mathcal O_v\) for each finite \(v\notin S\). The fractional ideal \(\mathfrak D\) attached to \(e_0\) on p. 130 comes from its differential idele. Its local inverse \(\mathfrak D_v^{-1}\) is the annihilator of \(\mathcal O_v\) for the pairing \((a,b)\mapsto e_{0,v}(ab)\), by Weil's definition of a differential idele and of the order of a local character.

For \(c\in R\setminus\{0\}\), `IsKPRestrictedGaussRepresentativeSet` specifies a finite set \(T\subset R\) that maps bijectively to \((R/cR)^\times\). It requires \(Xd/c\) to annihilate \(\mathcal O_v\) under \((a,b)\mapsto\psi_v(ab)\) for each \(d\in T\) and each \(v\in S\). At the source character and \(X\ne0\) this condition is the bound \(|d|_v\leq |c\mathfrak D_v^{-1}X^{-1}|_v\) on p. 131. The annihilator condition also makes sense at \(X=0\).

`kpRestrictedGaussSum` is a finite evaluator on a supplied \(T\), with parameters \(X\in K\) and an additive character \(\psi\) of \(\mathbb A_K\). With the source parameters and a representative set satisfying the predicate, its value is

\[
g_{\mathfrak A}(\varepsilon,X,c)
 =\sum_{d\in T}
    \varepsilon\!\left(\left(\frac d c\right)_{\mathfrak A}\right)
    \prod_{v\mid\infty}\psi_v(Xd/c).
\]

For a unit modulus the restricted product is empty. This also covers a choice of zero representative in the quotient by that modulus.

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–131 (PDF pp. 95–98), especially the definitions on p. 131.
- A. Weil, *Basic Number Theory*, 2nd edition (1973), II §5, Definition 4 and Proposition 12, pp. 41–42, and VII §2, Definition 4, p. 113.
