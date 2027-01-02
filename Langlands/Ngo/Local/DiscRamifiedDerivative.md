# Differentiating coefficients after a change of parameter

`Langlands.Ngo.Local.DiscRamifiedDerivativeStatement` concerns a field map
$f:K\to L$ over $k$ and a $k$-algebra endomorphism $\varphi$ of $L[[X]]$
fixing the coefficients and taking $X$ to the image of a series $\tau\in K[[X]]$
with zero constant term. Let $d$ and $D$ be dual-number sections over $k$ on
$L$ and $L[[X]]$ respectively. Suppose the infinitesimal part of $d$ vanishes
on $f(K)$ and that of $D$ acts coefficientwise by the infinitesimal part of $d$.
Then $D$ commutes with $\varphi$, acting by $\varphi$ on both dual-number
coordinates. This part permits $\tau=0$.

Let $R$ and $F$ be fraction fields of $K[[X]]$ and $L[[X]]$ respectively.
Suppose $j:L[[X]]\to E$, $g:F\to E$ and $e:R\to E$ are maps over $k$ into
a field. On the respective series rings, $g$ agrees with $j\circ\varphi$
and $e$ with $j$ after applying $f$ to coefficients. If dual-number maps on
$F$ and $E$ agree with $D$ along the fraction map and $j$ respectively,
they commute with $g$, and the map on $E$ has zero infinitesimal part on $e(R)$.

This auxiliary statement for the fixed flag dimension problem of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47, is derived
from the product rule and uniqueness of extension to fractions. It allows one
to change the disc parameter to split a regular semisimple element while
keeping a splitting frame over $R$ constant under coefficient differentiation.
