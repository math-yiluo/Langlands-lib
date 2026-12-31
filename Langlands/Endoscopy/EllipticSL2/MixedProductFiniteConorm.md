# Uniform expansions from finite subfamilies

Fix the global tests `f i, g i`, their mixed sums `P,Q` on corresponding
positive central translates, and the orbital data of
`MixedProductSampledConorm`. Let `U,V` be fixed finite bounds on the
supports after summing over half-traces and finite trace tuples, and put

\[
  D_0 = |U|+|J|\,2^{|I|}\,|V|.
\]

For a finite set `s` of pairs of a family member and a translate,
`Mixed.BoundedOn` requires one bounded source expansion and one bounded
target expansion on `s` for each linked pair and choice of orbital data.
Different finite sets may use different coefficients. The bounds and the
original global functions stay fixed.

Assume a nonempty set of selected real places, a globally nonsquare
parameter with nonsquare images at the selected places, an open window,
and regular agreement of the mixed sums on the whole family of translates.
`boundedConorms_iff_finite` gives an equivalence between the following
conditions.

* `BoundedConorms` holds uniformly over the whole family of translates.
* `BoundedOn` holds for **every** finite `s` of size at most \(D_0+1\).

The bound concerns the size of each subfamily. The collection of
subfamilies can be infinite. These assertions do not themselves require
matching of the global orbitals.

For the forward implication restrict the two expansions. Conversely,
`exists_references` selects a set of at most \(D_0\) indices on which
agreement determines the source expansion values throughout the family.
The same set determines the target values by `Samples.target_eq`. Its
proof converts one target expansion to a calibrated source expansion and
uses `Samples.compare_iff` to compare it with the other target.

`Samples.glue` takes the coefficients on the selected set. For any further
index choose coefficients on the set enlarged by that one index. Both
choices reproduce the same global orbitals on the selected set, separately
on each side. Consequently they give equal values at the further index,
so the original coefficients work on the entire family. This argument
needs agreement of values on the overlap, without uniqueness of masses.
