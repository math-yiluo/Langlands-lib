# Residue degrees in a Howe factorization compositum

Let \(K/F\) be a finite extension of \(p\)-adic fields, \(E/F\) an unramified
Galois subextension, and \(D\) an intermediate field. Set \(M=ED\),
\(r=[E:F]\), and \(f=f(D/F)\), where \(f(B/A)\) denotes the residue degree of
an extension \(B/A\). The theorem `howeCompositum_ramificationIndex_eq`
proves that \(M/D\) is unramified. The theorem
`howeFactorizationCompositumArithmetic` proves both degree formulas
\[
 [M:D]=\frac{r}{\gcd(r,f)},\qquad f(M/E)=\frac{f}{\gcd(r,f)}.
\]

The proof transports the integer map along \(E\hookrightarrow M\) through
the comparisons between spectral and canonical integer rings. Reduction
gives an injective map of residue fields. On integer representatives this
map intertwines each automorphism of \(M/D\) with its restriction to \(E/F\).
The faithful residue action on \(E/F\) and injectivity of Galois restriction
therefore give a faithful residue action on \(M/D\), which forces equality
of the absolute ramification indices of \(M\) and \(D\).

Arithmetic Frobenius over \(D\) restricts to the \(f\)-th power of arithmetic
Frobenius over \(F\) since the residue cardinality of \(D\) is the \(f\)-th
power of that of \(F\). Comparing the orders gives the first degree formula.
Multiplicativity of residue degrees along \(F\subseteq E\subseteq M\) and
\(F\subseteq D\subseteq M\) gives \(r f(M/E)=f[M:D]\), which yields the
second formula.

These are the compositum degrees used in the coefficient-involution and
resultant parity comparison in [Waldspurger (1991), §VII.3(ii),
p. 889](https://doi.org/10.4153/CJM-1991-049-5).
