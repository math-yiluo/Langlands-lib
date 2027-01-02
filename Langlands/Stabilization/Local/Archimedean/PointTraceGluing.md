# Gluing finite-order expansions on a regular open set

`PointTraceGluingStatement` isolates the uniqueness and compactness
argument at the end of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. II, IX.8.7, printed pp. 1130, 1134–1135
(PDF pp. 570, 574–575). It uses fixed normed coordinates for the torus
variable and for each spectral plane. In (9) the functional $J(x)$ is the
orbital evaluation of epsilon on compact-finite classes as in `RealPointTrace`.
This gluing lemma works for any $J$ with the indicated local expansions.

Let $s\subseteq\Omega$ be the regular open set and let $\rho$ be positive
on $s$ and bounded above on $s\cap K$ for every compact $K\subseteq\Omega$.
In the application $\rho$ is the distance to singularity. On a set $V$,
`U.JointBound` for plane $i$ and order $j$ means that for some natural
$d,N$ and real $C\ge0$,
$$
 \rho(x)^d\|D^j_{(x,y)}\xi_i(x,y)\|\le C(1+\|y\|)^N
 \quad (x\in V,\ y\in H_i).
$$
The norm is the operator norm of the full real derivative in both
variables. This controls mixed derivatives of total order $j$ by evaluation
on the appropriate tuples of directions.

For each $m$ and each point of $\Omega$, including singular points, assume
`U.LocalExpansion` on the regular part of an open neighborhood. This gives
a `U.PointSolution` at each regular point, joint $C^m$ regularity there,
and the displayed bound for every $j\le m$. Point solutions use polynomial
growth, the bilinear character pairing and the inverse scalar symmetry of
`AffineSpectrum`. Assume also `U.Multipliers` for spectral separation.

The conclusion `U.SmoothExpansion` gives one family, smooth in both variables
on the regular set, with the same pointwise formulas and bounds for each
order on $s\cap K$ for every compact $K\subseteq\Omega$. The family is
unique on $s$ among point solutions. Construction of the finite-order local
families and the choice of compatible coordinates are separate inputs.
