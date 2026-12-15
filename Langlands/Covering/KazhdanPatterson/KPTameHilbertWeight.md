# The common field degree and determinant character for a scalar power

Let $L$ contain a primitive $n$th root of unity, with $n>0$. For $x\in L^\times$
let $R$ be the splitting field of $X^n-x$ over $L$. If $s\in\mathrm{GL}_d(L)$
satisfies $s^n=xI$, every irreducible factor of its characteristic polynomial
has degree $[R:L]$, and $[R:L]$ divides $d$.

Indeed `kpScalarPowerFactor` identifies the field obtained by adjoining a root of
any irreducible factor of the binomial with $R$. Multiplication by the roots of
unity supplies all the roots and the chosen root generates the field.
`kpScalarPowerFactorRank` uses the annihilating polynomial to see that each
irreducible factor of the characteristic polynomial divides the binomial.
Induction by prime factors adds the degrees with multiplicities.

`kpTameHilbertWeight` proves `KPTameHilbertWeight`. Take $L$ to be a
nonarchimedean local field of characteristic zero containing a coefficient
field $F$ with a primitive $n$th root of unity. Assume $n$ and $x$ are valuation
units. For $k=\pm1$ and a faithful character $\varepsilon$ of $\mu_n(F)$, put
$\chi=(\varepsilon\circ\mathtt{kpIntegralHilbertWeight}(k,x))^{-1}$, using
transport of roots of unity from $L$ to $F$. Then $\chi$ is trivial on units
and its kernel is the norm subgroup of $R/L$, of index $[R:L]$.

This extends the determinant calculation of `KPIrreducibleHilbertWeight` to the
scalar powers in `KPIntegralFactorComparisons` with arbitrary multiplicities.
Faithfulness preserves the kernel, identified by `kpIntegralHilbertWeight_ker`.
The abelian norm index theorem applies to this radical field after realizing
$L$ as a finite extension of the $p$-adic numbers. The unit assertion follows
from the tame Hilbert symbol of two units.
