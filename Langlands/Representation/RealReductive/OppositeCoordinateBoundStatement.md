# Local compact bounds for the opposite coordinate

Let $P$ be minimal and let $S$ denote its inducing subgroup. For a group element $g$ with
\[
\mathfrak n_{\bar P}\cap\operatorname{Ad}(g)\mathfrak n_P=0,
\]
`OppositeCoordinateBound` asserts that there are an open neighborhood $U$ of $g$ and a compact subset $K$ of the opposite radical such that $ns\in U$, with $n$ in the opposite radical and $s\in S$, implies $n\in K$. The opposite radical is expressed using `coverNbar` for the identity covering. The hypothesis does not require $g$ to admit such a factorization.

This local estimate is designed to control the restriction of averaged tests to an opposite cell. The determinant formula of `LanglandsClassification.OppositeRadicalGrowth` relates compact representatives to the split coordinate of $n$. The shell estimate in `LanglandsClassification.OppositeXiIntegrability` gives compact control from an upper bound on that coordinate after applying the half-sum of positive roots.
