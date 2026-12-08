# Products of segment socles with distinct initial weak classes

The initial scalar norm of a cuspidal segment is the norm of the scalar of the
lift of \(a^n I\) on its first member. For \(a\) of absolute value below \(1\), the
scalar norms strictly decrease along the segment. Equal weak classes give equal
scalar norms.

`KPMultisegmentOrdering.permute` reindexes the segments and preserves their
multiset and total degree. In positive degree, fix a coherent choice of
segment socles with irreducible products of weakly unlinked pairs. Assume
`KPProductCalculus`, `KPProductCommutationProperty` and `KPWeakLinkOrientation`.
Permuting the factors preserves the product of their scalar values, so the
reordered family has an induced product for the same central character.
For pairwise weakly unlinked segments, enumeration independence identifies
this product with the original one.

The Lean argument then orders the segments by increasing initial norm. If the
initial weak class of a later segment occurs in an earlier segment, its norm is
at least the initial norm of the earlier segment. Strict decrease forces that
occurrence to be the first member, contrary to distinctness of the initial
weak classes. The proof uses `KPTensorFactorsFor` and
`KPSegmentHeadSupportFor` to compare the support of a segment factor with
its members and to put the initial class in each Jacquet head. Head
avoidance then makes every support matrix diagonal.

The product and commutation hypotheses give a realization in the reverse
order with the same central character. The
`KPJacquetInductionSupportCriterionFor` premise gives multiplicity one
from diagonality. The irreducibility criterion supplied by
`KPProductCalculus` applies to that multiplicity and the two realizations.

This specializes the irreducibility assertion used by Kaplan, Lapid, and Zou
in the proof of Theorem 7.5, p. 1084. The head-avoidance argument follows the
use of Jacquet multiplicity in Mínguez and Sécherre, *Représentations lisses
modulo \(\ell\) de \(\mathrm{GL}_m(D)\)*, Corollary 7.32, §7.3.5. The
scalar-power norms order the segments for the covering group.
