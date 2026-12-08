# Products of segment socles with distinct initial weak classes

The initial scalar norm of a cuspidal segment is the norm of the scalar of the
lift of \(a^n I\) on its first member. For \(a\) of absolute value below \(1\), the
scalar norms strictly decrease along the segment. Equal weak classes give equal
scalar norms.

`KPMultisegmentOrdering.permute` reindexes the segments and preserves their
multiset and total degree. Permuting the factors preserves the product of their
scalar values, so the reordered family has an induced product for the same
central character. For pairwise weakly unlinked segments, enumeration
independence identifies this product with the original one, assuming
irreducibility for weakly unlinked pairs.

The Lean argument then orders the segments by increasing initial norm. If the
initial weak class of a later segment occurs in an earlier segment, its norm is
at least the initial norm of the earlier segment. Strict decrease forces that
occurrence to be the first member, contrary to distinctness of the initial
weak classes. The Jacquet head support of each segment socle contains its
initial class, so head avoidance makes every support matrix diagonal.

The same hypotheses give a realization of the product in the reverse order,
with the same central character. The Jacquet multiplicity criterion then gives
irreducibility in positive degree.

This specializes the irreducibility assertion used by Kaplan, Lapid, and Zou
in the proof of Theorem 7.5, p. 1084. The head-avoidance argument follows the
use of Jacquet multiplicity in Mínguez and Sécherre, *Représentations lisses
modulo \(\ell\) de \(\mathrm{GL}_m(D)\)*, Corollary 7.32, §7.3.5. The
scalar-power norms order the segments for the covering group.
