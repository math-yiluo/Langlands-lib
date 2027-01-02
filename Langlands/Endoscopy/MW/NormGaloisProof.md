# Transport of matching by the geometric actions

`normGalois` proves `NormGaloisStatement`. The key point is `fix_all`.
All elements of a pinned fibre induce the same automorphism $P$. If twisted
conjugation by $w$ fixes one of them, then $P(w)=w$, so it fixes them all.
By `fibre_iff`, the pinned origin of the chart belongs to this fibre.

Take a witness of geometric matching with source origin $e$, torus
parameter $t$ and conjugators $x,u$. For the corrections $v,w,y$ and
coordinate $s$ supplied by `GaloisSquare`, `ActsOnCentre` supplies the
pinned origin
$$
 f=v\sigma(e)\alpha(v)^{-1},\qquad \bar f=\sigma(\bar e).
$$
Here $\alpha$ denotes the extended source twist. The identity `source_calc`
uses $w^{-1}f\alpha(w)=f$ to combine the corrections. The source point
transports to the twisted conjugate of $i(s)f$ by $wv\sigma(x)$. On the
target the descent action acts on each coordinate of the pair. Conjugating
a pair conjugates just its group coordinate, by the multiplication laws of
`IsInduced`. Thus the new target conjugator is $y\sigma(u)$. This proves
`send`. Apply it to the inverse automorphism to obtain the reverse inclusion
of the two sets of points.

For existence, forget the factorization of the source correction and use
$wv$ in `NormCentre.CarriesTori`. Then `normCentre` gives the central
restriction and induced space. `spaceNorm` supplies coordinates and the
class comparison, `equivariant` applies to that same space, and
`endoscopicFixed` gives the fixed point criterion under the Galois hypothesis.
