# The elliptic coefficient at a unipotent index

Fix a coefficient case over $V$, a family of proper Levi subgroups,
and an enlarged set of places $S$. Use the data `X : L.Level S`
of `InvariantLevel` and the relative Weyl group orders `W`. The
predicate `OrbitalLevis.Level.UnipotentFormulaAt X W γ` records the
following equality together with finite support of the inner sums at
every contributing index.
\[
 a^G_{\rm ell}(\gamma)=a^G_{\rm ell}(\gamma,S)
 +\sum_{M\ne G}\frac{|W_0^M|}{|W_0^G|}
   \sum_\mu \operatorname{res}^G_M(\gamma,\mu)
   \sum_{k\in K^V_{\rm ell}(M,S)} a^M_{\rm ell}(\mu k) r^G_M(k).
\]
The left side is at $V$. The first term on the right is the full group
row evaluated on the unit at the added places. The condition for a
proper Levi concerns each $\mu$ with nonzero restriction coordinate.
The sums use `finsum`, as in `OrbitalLevis.Level.FormulaAt`. The two
support clauses are the same in both predicates.

This is an internal variant of the row in James Arthur, *A stable trace
formula I. General expansions*, §2, (2.8), pp. 31–33. The intended
application takes every $\gamma$ in the unipotent range, including those
outside the elliptic range. The predicate itself can be evaluated at any
index. It does not assert that the equality holds. In particular, the
ordinary row `FormulaAt` has $a^G(\gamma)$ on the left. Given either row,
the module proves that the other holds exactly when $a^G(\gamma)$ and
$a^G_{\rm ell}(\gamma)$ agree, by comparing the two left sides with
their common right side.
