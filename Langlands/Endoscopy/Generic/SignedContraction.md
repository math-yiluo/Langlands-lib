# Contraction by the principal torus in general linear coordinates

`SignedContractionStatement` supplies the contraction hypotheses of
`ChartContractionStatement` from the weights in `SignedDirectionsStatement`.
It uses the entry estimates of `SplitBC.SplitContractionStatement` on the
full matrix space, allowing a normed extension and a change of coordinates.

Let $F$ and $E$ be nontrivially normed fields with $E$ complete and a
normed $F$-algebra. Use any continuous linear equivalence
$i:Y\to M_n(E)$ from a normed $F$-space. Suppose $a:F^\times\to
\mathrm{GL}_n(E)$ is a homomorphism whose conjugation multiplies the
$(j,k)$ entry by $t^{2j-2k}$ for parameter $t$.

For $|s|<1$ and $u$ upper unitriangular,
$a(s^m)^{-1}u a(s^m)$ tends to the identity. There are continuous linear
maps $D(t)$ on $Y$ realizing conjugation by $a(t)$ in the coordinates $i$
and a single constant $C>0$ such that for $|t|\le 1$,

* if $i(y)$ is strictly upper triangular, then
  $\|D(t^{-1})y\|\le |t|^2 C\|y\|$,
* if $i(y)$ is lower triangular, then $\|D(t)y\|\le C\|y\|$.
