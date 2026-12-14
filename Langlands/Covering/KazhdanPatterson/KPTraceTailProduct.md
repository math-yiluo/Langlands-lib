# The common complementary factor of restricted orbital products

This is a restricted product calculation derived from `kpTraceTailUnit_eventually` for the geometric side of the trace comparison. For a finite set $S$ of finite places, `kpTraceTailIndicator` is one when the adelic matrix is integral at every finite place outside $S$, and zero otherwise. The congruence lemma records its dependence only on these places.

`kpTraceTailProduct_eq` splits a product of complex numbers whose factors outside the selected set (all infinite places together with $S$) are the local indicators of integrality of a single adelic matrix. If this matrix is integral everywhere outside the selected set, the multiplicative support is contained in the selected set. Otherwise there is a zero factor. Restrictedness of the adelic matrix ensures finite multiplicative support, so the full `finprod` vanishes in this case.

`kpTraceTailAgreement` expresses equality of the covering and linear unit factors for every conjugator outside the selected set. For a coefficient group killed by $n$, a rational matrix $x$ with regular semisimple $x^n$, and a restricted representative $z$ above $x^n$, `kpTraceTailAgreement_exists` takes the finite places of the exceptional set in `kpTraceTailUnit_eventually`. Every enlargement satisfies the same agreement. The set may depend on $x$ and $z$.

`kpTraceTailAgreement.product` applies the splitting to covering factors on the conjugate of $z$ by a restricted lift of $a$. Evaluation of the projection identifies the complementary factor with the indicator evaluated at $a^{-1}xa$ on the linear side. No restrictions on the selected factors enter the splitting.
