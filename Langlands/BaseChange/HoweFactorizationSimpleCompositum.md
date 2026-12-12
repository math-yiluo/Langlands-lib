# The simple field and the compositum in tame Howe descent

Let \(K/F\) be a finite extension of \(p\)-adic fields and \(E/F\) an
unramified Galois subextension. For \(\delta \in K\), put \(D=F(\delta)\),
\(Q=E(\delta)\), and \(M=ED\). Write \(r=[E:F]\) and \(f=f(D/F)\) for
the residue degree of \(D/F\).

`howeSimpleCompositumEquiv` is an \(E\)-algebra equivalence \(Q\simeq M\)
that preserves the image of each element in \(K\). The proof identifies
the restriction of \(E(\delta)\) to an intermediate field over \(F\)
with the supremum of \(E\) and \(F(\delta)\). It uses that equality of
carriers to build the equivalence in both directions.

`howeFactorizationSimpleCompositum` proves
\[
 [M:D]=\frac{r}{\gcd(r,f)},\qquad f(Q/E)=\frac{f}{\gcd(r,f)},\qquad
 [K:Q]=[K:M].
\]
The first formula comes from `howeFactorizationCompositumArithmetic`.
For the second, the equivalence induces an isomorphism of integer rings
and then of residue fields. Equality of absolute residue cardinalities
gives equality of the two relative residue degrees by injectivity of
exponentiation with base the residue cardinality of \(E\).
The last equality follows from the tower formula over \(E\) and
\([Q:E]=[M:E]\).

The residue degree and ambient dimension identify the parameters of
the ordinary germ recurrence with those on the inducing side of
the twisted descent in §VII.2–3. [Waldspurger (1991), pp. 887–890](https://doi.org/10.4153/CJM-1991-049-5)
