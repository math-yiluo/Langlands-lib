# A single neighbourhood test at zero

`OrbitalOriginBoundStatement` uses the field, connected reductive group,
kernel and coherent measures of `OrbitalBoundStatement` from `OrbitalBound`.
For each regular semisimple $X$, put $T=G_X(F)$. There must exist a compact
clopen set $V$ containing zero in the rational Lie algebra, a neighbourhood
$U$ of zero in the same space and a real number $c$ such that

$$
  |J(Y,\mathbf 1_V)|\le c
  \qquad(Y\in U\text{ regular semisimple},\ G_Y(F)=T).
$$

The two neighbourhoods can be different and may depend on $X$. The
characteristic function is `Hecke.TestFunction.characteristic`. The factor
in $J$ is the square root of the absolute discriminant, as in `Kernel.J`.
This is the special estimate suggested by restricting the one-Cartan
bound to a single test near zero.

`OrbitalDilationStatement` is the converse reduction. It asserts that this
estimate implies `OrbitalBoundStatement`, which allows every Schwartz–Bruhat
test and all regular points with the prescribed centralizer. Its motivation
is the compact Cartan support given by `CartanPropernessStatement`. A single
nonzero scalar can shrink that compact set into $U$ and the support of the
test into $V$. The quotient measure is unchanged along each such dilation
by coherence, and the change of discriminant is fixed on this Cartan.
These are internal statements about the normalized orbital integral. This
module states both propositions and proves neither.
