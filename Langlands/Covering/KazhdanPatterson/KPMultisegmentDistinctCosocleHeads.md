# Products of segment cosocles with distinct final weak classes

An enumeration has `HasDistinctFinalWeakClasses` when the map from its
positions to the weak classes of the last members is injective. For the
Hilbert-pairing Kazhdan–Patterson family, the module proves irreducibility
of a positive-degree product of segment cosocles under this condition,
pairwise weak unlinking, and irreducibility for weakly unlinked pairs.

The proof uses the scalar norms of the lift of \(a^n I\) for an element
\(a\) of absolute value below \(1\). These norms decrease strictly along
each segment and agree on weakly equivalent members. Enumeration
independence allows the factors to be arranged by decreasing final norm.
If the final weak class of a later segment occurs in an earlier segment,
the scalar norm of the occurrence is at most the earlier segment's final
norm. Since each segment attains its minimum norm at its last member, the
occurrence must be the final class of the earlier segment, contradicting
distinctness.

Every Jacquet head of a segment cosocle contains its final weak class by
`KPSegmentCosocleHeadSupport`. The avoidance just established in the
earlier factors forces the Jacquet support matrices to be diagonal.
Together with the realization of the product in reverse order, this gives
irreducibility by the Jacquet multiplicity criterion.

This is a case of the irreducibility assertion used by Kaplan, Lapid, and
Zou in the proof of Theorem 7.5, p. 1084. The Jacquet multiplicity argument
uses the same head-avoidance mechanism as Mínguez and Sécherre,
*Représentations lisses modulo \(\ell\) de \(\mathrm{GL}_m(D)\)*,
Corollary 7.32, §7.3.5.
