# From a paired comparison on a diagonal model to the local identity

`pairedLocalIdentity_of_placeComparison` gives a sufficient condition for `PairedLocalIdentity`. The construction adapts the diagonal model argument of `DiagonalPlaceComparison` to the two character lattices. It uses a section for the first Levi quotient and transports toral points to the second datum.

## The comparison required

`PlaceComparison` concerns one model, two normalized families, a jet order $a$ and a section degree $m$. The section must be transverse with retained order at most $|I_A|a$, where $I_A$ indexes all roots of the first datum. The retained integral regular parameters must have paired representatives, with the first parameter represented by the section. For every branch list and associated `BranchTables`, the comparison asks that the retained positive table convolved with the auxiliary tables match on the paired Levi interval.

In `LargeComparison` fix a tame exponent $r>1$ divisible by the group order. For each $a$ and each prescribed lower bound on $m$, one may choose $m$ above or at that bound, then a residue size threshold. The place comparison must hold at all unramified stages beyond the threshold with degree congruent to one modulo the group order, given a paired regular choice at infinity. It is tested for every normalized pair of families and every model at the specified splitting degree. The theorem requires this hypothesis for the actions with group order prime to the characteristic occurring in the reduction to effective actions. It does not prove the whole comparison.

## Constructing nearby products

`LargeComparison.nearby` starts with an integral regular parameter on the first side and paired representatives satisfying the two jet depth bounds at $n$. It chooses $r=(p+1)|\Gamma|$ and $a=\operatorname{leviJetOrder}(M_1,n)$. The degree lower bound is the maximum of the two bounds for `exists_transverse`. Enlarge the residue threshold to satisfy both the section theorem and the existence theorem for the diagonal model.

At each permitted stage, form a jet of the base-changed first representative. The eventual existence of sections and the unique lifting theorem make this jet liftable. Take a tame resultant and a transverse section. Its retained expansion gives an integral regular parameter with representative matching the original to depth $n$. `ToralMatch.exists_paired` gives the second integral regular lift with the same accuracy. The upper root depth on the first side and $n\leq a$ give the required retained order bound.

Enumerate the exceptional places and use `BranchTables.nonempty` to supply the auxiliary tables. The hypothesized comparison now yields `Whole`, hence `Table.Compared` by removability of the auxiliary factors. This proves `NearbyComparison`. Finally `pairedLocalIdentity_of_nearby` applies the earlier descent through local constancy, normalization and the effective quotient.
