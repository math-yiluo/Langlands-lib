# Relative coordinates on the imaginary centre plane

Fix an interval chart $D$ with $m$ intervals and an interval $k$. Write $w$ for the weighted centre vector of a Euclidean parameter $v$. The map `relativeCoordinates` takes $v$ to $(w_k-w_j)_{j\ne k}$. If all differences vanish, the common value times the total weight is zero. Positivity of the total weight gives injectivity. Both dimensions are $m-1$ by `finrank_plane` and the cardinality of the complement of one point. This gives a continuous linear equivalence. The first slot of each interval controls $|w_i|$ by $\|v\|$.

The construction is motivated by products of simple poles with a common first index. Define `relativeMajorant` by multiplying `dyadicMajorant n` in all these coordinates. Its integral is at most $B n^{m-1}$ for $n\ge 1$ by `dyadicMajorant.product_bound`.

For $\operatorname{Im}z=w$, let $I$ be a set of pairs with real gaps at least $1+2^{-n}$, and at least $2$ when the first index differs from $k$. Then `relativeMajorant_poles` proves
\[
 \left|\prod_{(i,j)\in I}(z_i-z_j-1)\right|^{-1}
 \le \mathrm{relativeMajorant}(D,k,n,v)\,(2(1+\|v\|))^{2(m-1)}.
\]
Factors away from $k$ contribute at most one each. The remaining pairs inject into the coordinates by their second indices. At these indices `dyadicMajorant.pole` applies since the distance bounds both the real cutoff and the absolute imaginary difference. The other indices contribute at least one after weighting by `dyadicMajorant.base`.
