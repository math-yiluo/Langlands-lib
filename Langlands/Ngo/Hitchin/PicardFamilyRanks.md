# Affine dimension strata of Picard presentations

`PicardFamilyRanksStatement` gives a family version of the dimension
calculation in `PicardRankDimensionStatement`. This is a derived step
from the fibre comparison of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §4.9.3, towards the use of ranks in §§5.6.2–5.6.3
and the levels in §5.6.6.

Take a parameter \(c\) over \(U\) and a smooth affine commutative group
over the coefficient space. Fix a map \(p:S\to U\) and a function
\(\Delta\) of geometric points of \(U\) invariant under extensions of
algebraically closed fields. Assume the following two comparisons at
every geometric point \(z\) of \(S\).

* The group on the test curve at \(p(z)\) has unframed Picard affine
  rank \(m=\Delta(p(z))\).
* For a given smooth commutative group \(E/S\) of relative dimension
  \(d\), the fibre \(E_z\) admits a smooth affine homomorphism of
  relative dimension \(r\) to some unframed model for that test curve.
  The integer \(r\) is independent of \(z\).

The ranks of \(E_z\) are exactly \((a,r+m)\), where
\(a+m+r=d\) and \(a+m=d-r\). At a scheme point \(x\) of \(S\) the
affine dimension is \(r+\texttt{deltaAtPoint}(\Delta,p(x))\). For
every map \(q:T\to S\), the affine dimension stratum of index \(r+n\)
of \(q^*E\) is the inverse image of level \(n\) under \(p\circ q\).
This is an equality of sets of scheme points. It requires no flatness
of \(q\).

On the pointed open one takes \(c\) to be the regular parameter and
\(\Delta\) to be `cameralDelta`. A model of the sheaf of classes on
each fibre permits the identity comparison when it is the fibre of
\(E\), giving \(r=0\). For a regular framing with `HasFramingProjection`
the étale map to the kernel identifies \(r\) with the dimension of the
marking torus. The statement assumes the family and the comparisons.
It gives no existence theorem for such families.
