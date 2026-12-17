# The patch at a finite set of closed points

Let $X$ be a smooth separated curve over a perfect field $k$. For each
point $v$ in a finite set $s$ of closed points choose a `Coordinate X v`.
This is a `Hitchin.FormalDisc` over $k(v)$ whose centre in $X$ is the
canonical residue-field point. `coordinate_nonempty` applies
`Hitchin.smoothCurveFormalDisc` to that point, using the scalar structure
on $k(v)$ induced by $X\to\operatorname{Spec}k$.

Let $R$ be any commutative $k$-algebra and $X_R=\operatorname{Spec}R\times_k X$.
`ideal` is the extension to $X_R$ of the ideal of the reduced closed
subscheme with support $s$. The two pieces and the proposed intersection
are
$$
  U=(X\setminus s)_R,\qquad
  D=\coprod_{v\in s}\operatorname{Spec}((k(v)\otimes_k R)[[t]]),\qquad
  K=\coprod_{v\in s}\operatorname{Spec}((k(v)\otimes_k R)((t))).
$$
`away`, `discs` and `punctures` define these schemes over $X_R$. The maps
on the discs are those of `FamilyDisc.toFamily`. The arrow `intoDiscs`
uses the power series inclusions into Laurent series on the components.

`CartierDiagramStatement` asserts that there is an arrow $K\to U$ over
$X_R$ giving `FppfTorsor.IsCartierPatch` for these particular data. Thus
$U$ is the open complement of an effective Cartier divisor, $D\to X_R$
is affine, the inverse image of the divisor is Cartier and maps
isomorphically to it, and the overlap square is cartesian. This module
states the assertion and proves the existence of the coordinate choices.

The statement isolates the geometry needed for the Cartier version of
Beauville–Laszlo gluing. The reason for using residue fields and the
closed-immersion condition on truncations is that the residue extensions
are separable and a first-order coordinate must detect a uniformizer. The
expected local equation on the corresponding power series disc is then
$t$ up to a unit. This predicts the zero section over the divisor and
localization at $t$ over its complement, even with nilpotents in $R$.
