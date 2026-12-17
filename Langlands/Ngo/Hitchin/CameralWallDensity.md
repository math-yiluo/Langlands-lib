# Smooth points above a wall

`Langlands.Ngo.Hitchin.Wall.hits_wall` gives a density argument for the
incidence construction of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.7. In the notation of `CameralIncidenceTangent`, write $Y$ for
$T\times_C(B\times U)$ and $q:Y\to B$ for the projection. Assume that
evaluation is smooth and each fixed-point evaluation has geometrically
irreducible fibers. The condition `Jets` asks that at any rational point of
$U$ every prescribed dual-number point of $C$ arise by evaluation along a
dual-number point of $B\times U$ with constant parameter.

Let $a$ be prime in the coordinate ring of $T$. Assume that for some $d$
not divisible by $a$, the supplement condition holds at each rational point
of $V(a)\cap D(d)$. Every open $V\subset Y$ meeting the inverse image of
$V(a)$ then meets it at a smooth point of $q$.

First, $Y\to T$ is open by smooth base change. The image of $V$ contains
the generic point $(a)$ of the wall because it contains a specialization of
that point. Hence $V$ meets the inverse image of $V(a)\cap D(d)$. This
locally closed intersection contains a closed point by the Jacobson property.
Over the algebraically closed field this gives a rational triple $(v,b,x)$.

Keep $v$ and $x$ fixed. Apply `Jets` to a supplementary tangent at $f(v)$.
Its reduction gives another parameter $b'$ with the same evaluation, and
`smooth_incidence` gives smoothness at $(v,b',x)$. Both parameters lie in
the fiber of evaluation at $x$ over $f(v)$. Mapping that fiber into $Y$,
the preimages of $V$ and of the smooth locus are nonempty opens in an
irreducible space. Their intersection gives the required point, still over
$v$. The argument only needs the last point as a scheme point.
