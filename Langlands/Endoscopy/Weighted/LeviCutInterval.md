# The finite interval of invariant Levi cuts

For an invariant cut `h` with zero roots $M$, `h.Interval` consists of the
invariant cuts containing $M$, ordered by inclusion of their root sets. This
is a root-datum construction of the rational Levi index set for the splitting
in C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §§16–17. It uses the invariant integral cocharacters
appearing in `LeviDirections`.

The map to subsets of the finite root index type is injective. In particular
the summation has one term per root set, regardless of the number of defining
cocharacters. The least element is $M$, the greatest is the zero cocharacter's
cut, and intersection gives the meet. For the latter assertion take directions
$z,y$ cutting out the two subsets. Choose an integer $n$ strictly larger than
all absolute values of $y$ on roots. At each root on which $z$ is nonzero,
$|nz|$ is at least $n$. Thus $nz+y$ vanishes precisely on the intersection.
Choosing $y$ regular on the zeros of $z$ gives a regular invariant direction
on the entire datum, so `InvariantCut.directions` gives chamber data at every
cut from `LeviDirections` at a single Levi.

`h.cuts E` gives the indexing family for an induction `E` with original Levi
$M$. Its real spaces `h.spaces e` depend only on the original action and frame.
`flat_le_iff_le` proves that the flats reverse and reflect the order.
`h.centers` specializes `RootInduction.Cuts.centers_spaces` to this family,
using finite monodromy, an invariant metric, the original Levi directions and
an endoscopic chamber. The result supplies the centre hypotheses for peeling.
