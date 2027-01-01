# The ordinary Borel cutoff for smooth test pairs

`KPRankTwoBorelSmoothStatement` asserts `BorelSmooth F` for every number field $F$. It concerns the continuous projection on the ordinary adelic $\mathrm{GL}_2$ quotient. One maximal compact subgroup with the indicated Iwasawa decomposition and torus restriction data gives a family of canonical height cutoffs along the simple coroot. These sets are measurable and compact and the measures of their complements tend to zero.

Fix a finite set of finite places. For a smooth adelic test $u$ fixed on the left by the standard compact subgroups outside that set, there are smooth tests $U_l$ realizing every outside Hecke word $l$ on continuous scalar functions as in `RealizesSectionWord`. They work simultaneously for all smooth adelic tests $v$ in the second slot and all places $w$ outside the set. Neither input needs a finite span of translates at infinity.

Let $T(R,l)$ be the continuous cutoff diagonal of the canonical rows for $U_l$ and $v$. The first conclusion is `KPWeylLineExpansion w T`. It describes the diagonal up to an error tending to zero for each word by unitary lines with affine and opposite oscillatory terms. The crossed terms satisfy a common normalized discriminant identity at $w$. The assertion requires absolute integrability of the combined expression for all sufficiently large $R$.

The second conclusion is `LineAsymptotic` after insertion of the square of the normalized discriminant $(\operatorname{tr}^2/\det-4)^2$ at $w$. Its three terms have coefficients $1,-8,16$ with trace and determinant exponents $(4,-2),(2,-1),(0,0)$. The resulting expression has an affine asymptotic whose constant term is a line trace.

The formulation combines `exists_borelLeviExactData`, finite interpolation of diagonal pairings as in `KPLineGramFiniteStatement`, and the closure and difference criteria `KPRankTwoWeylClosureStatement` and `KPRankTwoWeylDifferenceStatement`. It is designed for smooth tests supported on the regular locus in trace comparisons. It makes no separate summability claim for the two crossed coefficients.
