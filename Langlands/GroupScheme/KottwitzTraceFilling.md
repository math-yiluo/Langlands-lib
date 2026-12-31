# Adding squares along periods

`TraceDecomposition.fill` compares functions related by a trace decomposition
of index $r$ over $K$. Let $K$ be finite over a field $F$ of characteristic
zero, and let $l:K\to F$ be a surjective $F$-linear map. Assume the spaces
are finite-dimensional and the functions $f,g$ obtained by composing the
original two functions with $l$ are even. The spaces then have equal
$F$-dimensions and admit linear maps $p,q$ to tuples on a common finite
index set, each bijective when restricted to the respective period subspace
(`PeriodCoordinates`). The functions
$$
 x\longmapsto \sum_i (p x)_i^2-f(x),\qquad
 y\longmapsto \sum_i (q y)_i^2-g(y)
$$
are related by a trace decomposition over $F$ of the same index. These
functions are defined by `fillPeriods`. For symmetric bilinear forms the
periods of the self-pairings give precisely the radical, motivating this
construction for the Killing forms.

The proof is by induction on the constructors of `TraceDecomposition`.

* For a common function choose a basis of its period subspace and extend
  the coordinate map by a linear retraction. Use the same choices on both
  sides. The scalar tower forces the two actions of $F$ to agree.
* A linear change of variables pulls back the coordinates and the periods.
* In a direct sum, evenness descends to each term by setting the other
  argument to zero. A period $(v,w)$ of the sum gives a period $v$ of the
  first term. Indeed, for translation by $(cv,cw)$ set the second argument
  to $-cw/2$. It becomes $cw/2$, so the second term cancels by evenness.
  The other component works the same way, and the converse follows by
  addition. Concatenate the two sets of coordinates and split the sum of
  squares accordingly.
* A transfer along a finite extension is absorbed by composing its
  functional with $l$. This explains the generality of the induction.
* For the pair from a division algebra, `division_periods` gives equal
  dimensions before restriction of scalars and trivial periods after
  transfer. Use empty coordinates and transfer the original comparison
  by $-l$.
