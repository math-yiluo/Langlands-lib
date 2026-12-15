# Reciprocal signs from the trace in rank two

Suppose $x$ is in $\mathrm{GL}_2(K)$ for a number field $K$, and $x^n$ is regular semisimple for positive even $n$. Its root-sum condition gives $\operatorname{tr}(x)\ne 0$ by `kpStarSignNonvanishing` and `kpRootSumDiscriminant_fin_two`. The family `kpRankTwoTraceSigns` maps the quadratic symbols
$$(-\det x,\operatorname{tr}x)_v$$
into the $n$-th roots of unity. At complex places this is one. For $n=2$ the value is directly the Steinberg symbol of the two local units in the multiplicative group of the completion.

`kpRankTwoTraceSigns_starFamily` derives compatibility with the rational splitting and finite twisted stars. Regular semisimplicity persists under base change. Thus `kpRankTwoTraceSign` at each finite place gives exactly the quadratic sign above, since determinant and trace commute with base change. The family has finite multiplicative support and product one by `KPTraceQuadraticProduct`. Applying `kpTrace_exists_star_family` incorporates the separate determinant correction and the raw power lift.
