# Finite left orbits for a finite family of truncated pairings

`KPTruncatedGramFiniteStatement` concerns a connected reductive group over a number field, with the smoothness, torus, root and Iwasawa data for Arthur truncation in the statement. The Iwasawa compact subgroup $K$ is maximal compact. Write $L$ for its inverse image in the group at infinity.

Fix a continuous left rationally invariant function $f$, adelic tests $u,v$ and a finite family of truncation parameters $p_j$. For a test $a$ let $B_j(a)$ be the restriction to the norm-one rational quotient of the truncation at $p_j$ of the right convolution of $f$ by $a$. Suppose each $B_j(u)$ and $B_j(v)$ belongs to $L^2$ for the quotient Haar measure. Then there are two adelic tests $u',v'$ with finite-dimensional left $L$-translate spans such that for every index $j$,

$$
\int B_j(u')\,\overline{B_j(v')}=\int B_j(u)\,\overline{B_j(v)}.
$$

The pair can depend on the finite family. This formulation is motivated by the finite sets of truncation radii in `KPFiniteWeylApprox`. It specializes `KPCompactGramInterpolationStatement` to compact translations on the quotient, using `KPTruncationCompactAverageStatement` to realize the averages as convolutions followed by truncation.
