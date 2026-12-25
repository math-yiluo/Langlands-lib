# Compact containment via the integral powers

`unipotentBounded` proves `UnipotentBoundedStatement`.

Write a unipotent matrix as $A=1+N$ with $N^d=0$. For each natural
number $m$ the binomial expansion gives
$$
 A^m=\sum_{i<d}\binom m i N^i.
$$
For $m+1<d$ the extra coefficients vanish, while for $d<m+1$ the omitted
powers vanish. The finite sum depends continuously on its scalar
coefficients. When the natural numbers lie in a compact set in the field,
all these powers therefore lie in the continuous image of a compact
product. The identity $A^{-1}-1=-A^{-1}(A-1)$ and commutation show that
the same argument applies to the inverse. Take the union of the two
compact sets to accommodate all integral exponents.

Apply `affineLinearEmbeddingStatement` to the group of the component.
Its rational matrix representation is a closed embedding. Embed the
matrix units as pairs consisting of a matrix and its inverse in the
opposite monoid. Both coordinates on powers are controlled by the compact
set just constructed. Pulling back the compact product through the
composite closed embedding proves `Component.Unipotent.isBoundedPoint`.
In the Hausdorff rational point topology, the closure of the cyclic
subgroup is then a compact subgroup containing the point. At a finite
place, the ring of integers of the completion provides the required
compact set of scalars.

Finally consider a rational orbit with representative $x$ and semisimple
part $s$. Each place outside $V$ is finite. At a place in $S$ the local
Jordan decomposition identifies the image of $s^{-1}x$ as unipotent.
Outside $S$ the images of $s$ and $x$ already belong to compact subgroups.
The two images commute by the rational Jordan decomposition. The product
of the compact sets bounds all powers of their quotient, so the cyclic
closure argument applies again.
