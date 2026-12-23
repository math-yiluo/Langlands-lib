# Diagonal tests for unipotent return

`UnipotentDiagonalStatement` is a reduction of the ordinary input to the
change of places in Arthur, *A stable trace formula I. General expansions*,
§2, pp. 32–34. The splitting formula there uses the unramified unit and
its constant terms. In `UnipotentRawExpansion`, taking the two Levi
indices equal leaves just one summand in the splitting formula. This
observation applies both to the full group and to each proper Levi.

Fix an identity part, a stable level `R` and an ordinary expansion `B`.
Assume the elliptic support inputs at the enlarged levels and semisimple
support of induction. At the original level for the full group and at the
enlarged level for the group and all proper Levis, take rational unipotent
lifts of the ordinary labels. Assume their raw coefficients project to the
elliptic coefficients on the unipotent ranges, in the sense of `ProjectsAt`.
The lifts need no prescribed splitting into classes.

For each proper Levi $M$ take a test $t_M$ at the added places. For every
factorization of its enlarged label $y$ with added class $k$, assume
$O_k(t_M)\ne0$ and the normalization identity

$$
  u_M^G(y) O_k(t_M) = r_M^G(k) u_M^M(y),
$$

where $u$ denotes `B.unit` and $r$ denotes `R.X.r`. This is an explicit
hypothesis on the classes that occur. It allows the weighted integral
$r_M^G(k)$ to vanish.

Each fixed-character test $f$ must have a single ordinary lift $d$ realizing
both full diagonal families by the given measures on $f$ and on its tensor
with the unit. For each proper Levi require one constant term $g$ of $f$
and an ordinary test $e$ realizing the enlarged diagonal family on
$g\otimes t_M$. For every $y$, induction of its original component to $G$
evaluated on $d$ must agree with induction to $M$ evaluated on $e$, in the
ordinary coordinates `B.ind` and `B.J`.

The conclusion gives `R.TestData` with raw expansion exactly `B`. In
particular, its constant-term identity is required for **every** constant
term of $f$. This reduction leaves the construction of ordinary lifts, the
single-level projections and the local unit comparison as hypotheses.
