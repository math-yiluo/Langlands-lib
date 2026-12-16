# Positive support and codimension for a fixed total weight

This is the finite partition step in the proof of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 5.7.2, pp. 103–104.
The formulation isolates the geometry used for local defects on a curve.
It states a conditional implication and does not assert interpolation or a
local codimension estimate for any specific family.

Let $X$ be a smooth relative curve over $B$ and let the parameter scheme
$A$ over $B$ be locally noetherian. A `GeometricWeight X A` assigns a
natural number to each pair consisting of a geometric parameter $b$ and
a point of $X$ over the same algebraically closed field $\Omega$ and the
same point $\operatorname{Spec}\Omega\to B$. The definition asks for no
compatibility under field extension.

* `totalWeightLocus w d` consists of the scheme points of $A$ admitting a
  geometric lift whose positive support is finite with sum $d$.
* For $c$ an ordered partition of $d$, `partitionLocus w c` consists of
  scheme points admitting a lift at which the entire positive support can
  be enumerated without repetition with weights given by the parts of $c$.

`PositiveSupportStatement` first identifies the total locus with the union
of the partition loci. The indexing type `Composition d` is finite. Indeed,
an enumeration of a finite positive support gives such a composition, and
conversely the range of a witnessing tuple is an appropriate finite set.
For $d=0$ only the empty tuple occurs. Different orderings can give
overlapping loci. This is a cover of sets of scheme points, with no claim
of local closedness of its pieces.

The second assertion applies if, for any geometric parameter and any $n$
distinct marked points with $1\le n\le d$ and weights between $1$ and $d$,
the following evaluation exists over each algebraically closed field of
definition $K\subseteq\Omega$ of the marked tuple. There must be a flat
map from $A_K$ to an affine space in $n$ blocks, such that at the lifted
parameter the image in each block has coheight at least its weight plus
one. Only the marked points have to descend to $K$.

Under this hypothesis each partition locus and the total locus have
`schemeCodim` at least $d$. The length of a composition and each part are
bounded by $d$. Thus `MovingPointIncidenceStatement` applies to nonempty
tuples, with the extra unit per part compensating for the moving point.
The resulting sum of weights is $d$. For the empty tuple the lower bound
is zero. Passing to the union uses the infimum over scheme points in
`schemeCodim`.
