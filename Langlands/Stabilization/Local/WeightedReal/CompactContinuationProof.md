# Proof of strong continuation from compact types

`compactContinuation` proves `CompactContinuationStatement`. Write $F$ for
the dense subspace of finite vectors, $H_i=p_i F$ for an isotypic block and
$j_i:H_i\to V$ for its inclusion. The regular parameter set $U$ is dense
because the real coordinate map $e$ is a homeomorphism and the regular
imaginary parameters are dense in those coordinates.

## Restrictions at regular points

Fix a chamber $S$ and $x\in U$, and write $T=T_S(x)$. Equivariance gives
an endomorphism of the finite-vector representation via `FiniteVectors.map`.
As a module endomorphism it commutes with the canonical projections by
`KFiniteDual.blockProj_comm`. On $F$ each $j_i\ell_i$ agrees with $p_i$,
so continuity and density give
\[
  j_i\ell_i T=T j_i\ell_i \quad\text{on } V.
\]
Idempotence of $p_i$ gives $\ell_i j_i=1$. Consequently the compression
$M_{i,S}(x)=\ell_i T j_i$ satisfies $j_i M_{i,S}(x)=Tj_i$ and
$\ell_i T=M_{i,S}(x)\ell_i$. The first identity gives norm preservation
since $j_i$ is an isometry. Finite dimensionality then gives surjectivity.
This argument requires no Hilbert space orthogonality of the blocks.

The inclusion also intertwines the inverses. Applying it to a transition
$M_{i,S}(x)M_{i,R}(x)^{-1}$ thus reduces the rank-one identity to the one
for $T_S(x)T_R(x)^{-1}$ on $U$. The given holomorphic matrices agree with
these restrictions on the regular slice. With the scalar root hyperplane
pole hypotheses, `unitaryContinuation` now gives unitary families $N_{i,S}$
with real analytic orbits and the rank-one transition law at all parameters.

## Extension to the Hilbert space

For each $v\in F$, choose a finite set $s$ with $v=\sum_{i\in s}p_i v$.
The function
\[
  g_v(x)=\sum_{i\in s}j_i N_{i,S}(x)(p_i v)
\]
is real analytic and agrees with $T_S(x)v$ on $U$. For any choices of the
finite sums, additivity, complex homogeneity and $\|g_v(x)\|=\|v\|$ hold
on $U$, hence everywhere by continuity in $x$. At each $x$ extend the
linear isometry $v\mapsto g_v(x)$ from $F$ to $V$ by
`LinearMap.extendOfIsometry`. Call the extension $B(x)$. For $x\in U$,
$B(x)=T_S(x)$ by continuity in the vector and density of $F$.

For $v\in V$ and $u\in F$, isometry and the triangle inequality give
\[
  \|B(y)v-B(x)v\|\le 2\|v-u\|+\|g_u(y)-g_u(x)\|.
\]
Choose $u$ within $\varepsilon/3$ of $v$ and use continuity of $g_u$ to
bound the last term by $\varepsilon/3$. This proves strong continuity.

## Surjectivity, inverse continuity and projections

Both sides of $B(x)j_i=j_i N_{i,S}(x)$ are continuous on each vector and
agree on $U$, so the equality holds everywhere. A finite vector $v$ as
above therefore has preimage
\[
  \sum_{i\in s}j_i N_{i,S}(x)^{-1}(p_i v).
\]
The isometry has closed range by completeness and its range contains the
dense subspace $F$. It is thus onto and defines a unitary $W_S(x)$.

For inverse continuity at $x$, set $w=W_S(x)^{-1}v$. Applying $W_S(y)$
to the difference of inverse images gives
\[
  \|W_S(y)^{-1}v-W_S(x)^{-1}v\|=\|W_S(x)w-W_S(y)w\|,
\]
which tends to zero by strong continuity on $w$. Finally, the equality
$\ell_i W_S(x)v=N_{i,S}(x)\ell_i v$ extends from $U$ by continuity in
$x$. Substituting $W_S(x)^{-1}v$ and applying $N_{i,S}(x)^{-1}$ gives
the inverse projection identity.
