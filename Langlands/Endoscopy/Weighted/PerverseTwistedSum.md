# From comparison on an open to twisted sums of traces

This is a sufficient criterion for the trace step in the cohomological comparison, motivated by Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Theorems 14.27 and 15.18. The criterion combines the open restriction and arithmetic trace results of `Langlands.Ngo.Nonstandard` with `TraceTwistedSum`. It does not assert a support theorem or identify the complexes for a Hitchin fibration.

Let $X$ be a separated scheme of finite type over a finite field $k$ and $\ell$ a prime invertible in $k$. For an arithmetic bounded constructible complex $K$, a finite family of Weil complexes $F_i$ on $X$ and natural numbers $r_i$, `OpenSum` asks for an arithmetic complex $L$ with Weil realization isomorphic to the iterated biproduct of $F_i(-r_i)[-2r_i]$. It also asks for an open immersion $j$ with restriction preserving the perverse heart. In each middle perverse degree the two objects for $K$ and $L$ must have no nonzero subquotient killed by restriction, and their restrictions must admit a common semisimplification.

`OpenSum.trace` gives the following identity at any point $y$ over the chosen degree-$n$ extension, including points outside the open.
$$\operatorname{Tr}_y(K)=\sum_i (|k|^n)^{r_i}\operatorname{Tr}_y(F_i).$$
The proof obtains quasi-compactness of the open immersion by Noetherianity, installs the abelian structures on the perverse hearts, and uses intermediate extension and `commonSemisimplification_iff` to lift the comparison degree by degree. `arithmeticTrace_eq_of_perverse` gives equal traces for $K$ and $L$. The isomorphism of Weil complexes and `trace_twistedSum` now compute the trace of $L$.

`OpenSum.map_trace_one` specializes to degree one and applies any ring homomorphism from the coefficient field to $\mathbb C$.
