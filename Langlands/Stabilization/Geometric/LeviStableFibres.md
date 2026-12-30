# Measuring induction of stable orbital sums

Arthur, *A stable trace formula. I. General expansions*, §1, pp. 16–22,
uses ordinary basis ratios (1.4), finite stable sums with a common
normalization (1.6), and the induction pairing (1.7). The following
criterion derives a comparison of such sums from the measures at the
individual orbits.

Assume the conjugacy measure, parabolic conjugacy measure, single-orbit
and Levi orbital scale statements, and the unipotent radical cell
statement. Fix Levi integration data $D$ and a linear map $C$ realizing
the normalized constant term on selected components $s$, extended by
zero off their local images. Assume the invariant adjoint identity for
$C$, regular normalizations for both distribution bases, smooth compact
support modulo the center for source tests and smooth approximation
on the source Levi.

Write $B_b$ and $B_c$ for basis-normalized ordinary orbital forms on
the Levi and the ambient group. Fix a regular stable class $\delta$ on
the Levi and $\epsilon$ on the ambient group. A map $\varphi$ sends
the ordinary orbits of $\delta$ to those of $\epsilon$. For
`MeasuredFibres`, every $b$ must admit lifts of $b$ and $\varphi(b)$
at some $i\in s$ satisfying `OrbitMatch` and `OrbitScale` with value
$k_b$. The former tests conjugacy almost everywhere along the radical.
The latter uses the actual parabolic measure, modulus and basis ratios.

`LeviStableFibresStatement` asserts linear independence of the ordinary
forms within every ambient regular stable class. If every $b$ has some
match in the fixed class $\epsilon$ on the selected components, there
is a unique map $\varphi$ giving such matches. For a map with matches
the function $k$ satisfying `MeasuredFibres` exists uniquely.
For such a function each $k_b$ is nonzero. Define the total
$$
 w_c=\sum_{\varphi(b)=c}k_b.
$$
For every ambient test $f$ and every related Levi constant term $g$,
$$
 S_\delta(g)=\sum_{c\in\epsilon} w_c B_c(f),
 \qquad S_\delta=\sum_{b\in\delta} B_b.
$$
Thus $S_\delta(g)=l S_\epsilon(f)$ for all these pairs if and only if
$w_c=l$ for every $c$. The map may have multiple or empty fibres.
The empty fibre contributes zero, and the criterion permits $l=0$.
If $\varphi$ is injective, the same proportionality is equivalent to
surjectivity of $\varphi$ and $k_b=l$ for every $b$. In this case $l$
must be nonzero.

Suppose a set of Levi regular stable classes detects stable nullity by
vanishing of their sums. If each class in this set admits a target,
a map and measured coefficients with constant fibre total, then
`StableRestriction` at any part $p$ is equivalent to `SupportedAt` there.
This last condition means induction of every unipotent basis element
vanishes away from $p$. The criterion leaves the construction of a
detecting set and of matches with equal totals to the application.
