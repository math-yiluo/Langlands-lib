# Integral representatives and the transfer average

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, restricts the parameter pairs to surviving twists and
chooses the torsion point of each such twist in the hyperspecial coset.
`IntegralTwistFamily` retains those choices for a `SurvivingClasses` family.
The two subgroups at each twist are the images in the ambient group of
the rational twists of the full and neutral geometric groups. At each
twist the Lie vectors index rational orbits in the transported geometric
class without repetition. Their exponentials give the displayed points
of this same family. The integral base condition holds for every twist,
including any with empty Lie fibre.

`of_reps` uses the domain and neutral subgroup conditions on the initial
exponential, together with `DiagramRowRealization`, to apply
`IntegralTwistRow.exists_of_row` to each vector. `ambient` identifies its
unipotent factor in the ambient neutral subgroup and records the Jordan
decomposition at the indexed point. `exists_of_enumeration` uses the
integrally positioned representatives in `DiagramClassEnumeration`.
Projection to the Lie vector is injective on each fibre because the twist
index is fixed there. Its image is the chosen set of representatives,
so both coverage and separation follow from the enumeration. The resulting
family retains the original labels and allows different finite index types
at different twists.

`SurvivingClasses.transferred_eq_average` gives the finite average from
§5.4 (2) in the normalization of `RegularSummands.transferred`. Write
$n$ for the number of surviving twists and $r(i,q)$ for the original
matching label of a pair. The result is

$$
  \mathrm{transferred}=n^{-1}\sum_i\sum_q
     \mathrm{factor}(r(i,q))\,\mathrm{integral}(r(i,q)).
$$

The proof applies `SurvivingClasses.fibre` at each original label, using
`InducedRegular.comparison` for the vanishing of omitted terms. Interchanging
the finite sums leaves one label per pair. By `index_eq` its multiplicity
factor cancels the divisor in `transferTerm`, which is nonzero by
`finiteIndex`. Thus the factors and integrals on the right are still at
the original representative. This formula does not assert separate
invariance of either value under the move to the descended point.
