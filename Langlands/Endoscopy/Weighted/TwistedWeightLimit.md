# The regular limit of the weight and common shifts

`TwistedWeightLimitStatement` specifies the limit used by
[`twistedUnitIntegral`](TwistedUnitIntegral.md). It isolates the analytic
and translation assertions in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§2.2–3, pp. 122–123, for an abstract root realization.

Let $R$ be a [root set](../../LinearAlgebra/GMFamilies.md) in a
finite-dimensional real inner product space and $a$ a Levi space. Then
the set of $\Lambda\in a^*$ where every $\theta_P(i\Lambda)$ is nonzero
is dense. Suppose the negatives of the heights $H_P$ form a
[positive orthogonal set](../../LinearAlgebra/GMFamilyOrthogonalSetLimitStatement.md).
Across each pair of adjacent chambers their difference in the indicated
order is a nonnegative multiple of the simple wall normal of the first
chamber. The statement gives the following conclusions.

* The functions $c_P(i\Lambda)=\exp(-i\Lambda(H_P))$ form an Arthur
  family. The sum of $c_P/\theta_P$ tends to `twistedWeight` at zero
  through the regular set. Every extension agreeing there and continuous
  at zero has this same value at zero.
* Replacing $H_P$ by $z+H_P$ on all parabolics leaves the weight unchanged.
  This shift multiplies the family sum by the common factor
  $\exp(-i\Lambda(z))$, which tends to one. Values of the height function
  on other subsets of the roots are immaterial.

For a system of Iwasawa heights the right action of the compact subgroup
preserves them and left translation by a Levi element shifts them by its
Levi height. This explains why a common shift is the relevant condition
for descent through the connected centralizer quotient. The statement
uses the positive orthogonal set hypothesis directly. Obtaining it from
a particular Iwasawa decomposition is a separate geometric question.
