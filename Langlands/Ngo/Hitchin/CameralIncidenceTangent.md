# Tangent lifting for the incidence projection

The local arguments here implement the infinitesimal part of the smooth
cameral locus calculation in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.7. Work over a field $k$ and write $B$ for the parameter scheme,
$U$ for a curve chart and $e:B\times U\to C$ for evaluation in coordinates.
The map `Wall.mark` fixes a rational point of $U$.

## Smoothness of evaluation

`Wall.smooth_at_variable_point` assumes $k$ algebraically closed, $B,U$
smooth, $C$ locally of finite type, and all fixed-point evaluations smooth.
At a rational point of the product, any tangent to $C$ lifts along the
fixed-point evaluation by `smoothThickeningLifting` for the square-zero
augmentation of the dual numbers. The resulting parameter tangent, with
the curve point fixed, proves tangent surjectivity. The smoothness criterion
applies since the product is smooth. A nonempty complement of the smooth
locus would contain a closed point, which is rational here.

## Lifting through the cover

For $f:T=\operatorname{Spec} S\to C=\operatorname{Spec} R$ induced by
$p:R\to S$, put $Y=T\times_C(B\times U)$. Suppose $T$ and $e$ are smooth
respectively over $k$ and over $C$. Then $Y$ is smooth over $k$ by base
change and composition. `Wall.smooth_incidence` tests the map $Y\to B$
at a rational point $(v,z)$ where $z$ has a tangent $j$ with constant
parameter whose evaluation $t$ satisfies `Wall.Supplement p v t`.

Given a parameter tangent $q$, `mix` takes the product of $q$ on the first
axis and the curve component of $j$ on the second. Evaluation gives a map
from $R$ to $k[\epsilon,\eta]/(\epsilon^2,\eta^2)$. On the second axis
this is $t$. `slide` sends $(\epsilon,\eta)$ to $(\epsilon,c\epsilon)$.
It preserves the first coordinate direction of the test and adds $c$ times
the second infinitesimal coefficient to the first, killing the mixed term.
By the supplement condition some $c$ makes the resulting tangent lift to
$T$ at $v$. The two compatible maps to $T$ and $B\times U$ define a tangent
to $Y$ lifting $q$. The rational tangent criterion now gives the asserted
membership in the smooth locus.
