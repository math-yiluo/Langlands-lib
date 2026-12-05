# Resultants for multiplication by field generators

Let \(K/E\) be finite separable, with generator \(a\in K^\times\), and let
\(\sigma\) be an \(F\)-automorphism of \(E\). Write \(A_a\) for the matrix of
multiplication by \(a\) in an \(E\)-basis of \(K\), and \(p=\min_E(a)\).
`cyclicInductionMultiplicationResultant` proves
`CyclicInductionMultiplicationResultantStatement`, which asserts

\[
  \operatorname{Res}(\operatorname{charpoly} A_a,
                     \operatorname{charpoly} \sigma(A_a))
  = N_{K/E}\bigl(p^\sigma(a)\bigr).
\]

Here \(\sigma(A_a)\) applies \(\sigma\) to each entry, and \(p^\sigma\) applies
it to each coefficient. The result holds for independent field universes and
any \(E\)-basis indexed by a finite ordinal.

The proof uses the power basis of \(a\) to identify
\(\operatorname{charpoly} A_a=p\). The characteristic polynomial commutes
with entrywise application of \(\sigma\). After passing to an algebraic
closure, the first polynomial splits into linear factors indexed by
the \(E\)-embeddings of \(K\). Multiplicativity of the resultant and
\(\operatorname{Res}(X-b,q)=q(b)\) give the product of the evaluations
of \(p^\sigma\) at the conjugates of \(a\). This product is the image of
the norm, and injectivity of the coefficient embedding proves the identity
over \(E\).

In a tower \(F\subseteq E\subseteq K\) with \(K/F\) finite, take a separable
generator of \(K/E\) and an \(F\)-embedding \(E\to L\) under which its
minimal polynomial splits. `map_minpoly_eq_prod_embeddingsExtending` gives
the splitting by giving \(L\) its \(E\)-algebra structure through the
specified embedding and identifying the resulting \(E\)-embeddings of \(K\)
with the \(F\)-embeddings having the prescribed restriction.
`card_embeddingsExtending` gives their cardinality \([K:E]\).
For `map_aeval_conjugated_minpoly`, \(L\) contains \(K\) compatibly over
\(F\) and \(E\). The coefficient embedding first applies \(\sigma\) and
then includes \(E\) into \(L\). The evaluation point is arbitrary in \(K\).

## Sources

Waldspurger uses the product of relative conjugate differences to compute
the resultant valuation in VII 3 (ii), equation (2), printed p. 888.
The norm identity and the splitting with prescribed restriction give an
algebraic form of that computation. [Waldspurger (1991)](https://doi.org/10.4153/CJM-1991-049-5)

The convention for the resultant of the two characteristic polynomials
is the ordered product of differences used for the transfer factor in
Henniart–Herb, §3.2, printed pp. 139–140.
