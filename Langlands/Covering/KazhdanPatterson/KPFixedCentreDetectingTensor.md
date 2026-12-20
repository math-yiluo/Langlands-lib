# Tensor assembly with a single orbital supercusp place

`KPTraceCoverData.IsDetectingTensor` separates the set $Y$ used to detect
an ordinary trace from $Y\setminus\{a\}$ used for pointwise matching.
This is the distinction between the two finite sets in
`HasEllipticMatchingFactors.isolatedTrace`. At $a$ the central averages
need only match by orbital integrals. Off $Y$ they are tame units and the
ordinary unaveraged factors are the tail units. The definition includes the
restricted tensor and both regularity conditions, an elliptic witness in
$Y\setminus\{a\}$, orbital matching at infinity and nonzero ordinary traces
at each place in $Y$. Regularity requires supercusp witnesses somewhere.

`HasOutsideUnits.exists_detectingTensor` assembles such a pair from
`HasDetectingLocalPair` at every finite place, the tame unit condition off
$Y$ and the indicated archimedean data. Here $a$ and $b$ are distinct places
of $Y$. Use the prescribed factors on $Y$, tail units outside it, and the
original infinite factors. This gives a restricted tensor by
`tensorFactors_of_tail`. In this construction both supercusp witnesses
come from $a$, and $b$ supplies elliptic support. For matching outside the
pointwise set, split into $a$ and the complement of $Y$. The former uses
the local orbital condition, the latter `IsTameUnitPair.finiteMatch` with
`kpSphericalOrbitalTransfer`. The ordinary Haar measures and test functions
from the local pairs witness simultaneous nonvanishing on $Y$.

`HasOutsideUnits.exists_detectingTensor_with` also preserves an arbitrary local predicate on each covered central average in $Y$ when the input pairs satisfy `HasDetectingLocalPairWith`. For these places, the piecewise definition of the tensor uses exactly the selected covered test. Rewriting the central average using this equality gives the predicate. Taking all predicates to be true yields `HasOutsideUnits.exists_detectingTensor`.
