# Transport of multipliers across extra central directions

The use of archimedean transfer in Arthur, *A stable trace formula III*,
§4, pp. 43–45, motivates a version of `CartanTransport` allowing an
additional space with a prescribed central parameter. `MultiplierPullback`
records the two analytic properties used under transfer. The map of labels
takes real strips to real strips. In the reverse direction, smooth invariant
multipliers with a finite support radius pull back to tests of the same
kind with matching Fourier–Laplace transforms on the specified labels.
`CartanTransport.toPullback` supplies these properties for the isometric
case.

For `CentralTransport` let $e:V\times U\to V'$ be a continuous real-linear
equivalence. In these coordinates each auxiliary Weyl element acts by an
original Weyl element on $V$ fixing the shift $s$, and trivially on $U$.
For each label $\kappa$, suppose some $w$ satisfies
$$ z'_\kappa(e(x,u))+s(x)=z_{p(\kappa)}(wx)+\xi(u) $$
for a fixed central parameter $\xi$. Setting $u=0$ shows that a strip of
width $r$ maps into one of width
$\max(r,0)\|e\|+\|\operatorname{Re}s\|$, using the maximum norm on the
product.

`CentralTransport.exists_pullback` chooses a smooth compactly supported
$b$ on $U$ with transform one at $\xi$, by `exists_laplace_one`. Write
$c$ for the scalar relating the pushforward of product volume by $e$ to
volume on $V'$, given by uniqueness of Haar measure. The pulled test at
$e(x,u)$ is
$$ c\exp(s(x)) f(x)b(u). $$
Smoothness follows by composition. The support bound follows by applying
the operator norm of $e$ to the maximum of the two support bounds.
The change of variables absorbs $c$ and the transform factors as a product.
The central factor is one and Weyl invariance removes $w$ from the other
factor. These hypotheses concern the parameter map and actions. Identifying
them for particular endoscopic data is separate.
