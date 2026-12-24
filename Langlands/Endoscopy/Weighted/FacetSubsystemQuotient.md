# Rational Lie quotients on same-torus subgroups

This is a direct consequence of the image criterion in `Chart.Subsystem`,
the coordinate descent equations of `FacetFixedGradeProof`, and the ambient
quotient theorem of `FacetQuotients`. It applies to a rational subgroup
$H$ with a specified closed embedding $j$ and surviving root set $S$.
The ambient chart realizes $t$, and $s$ is a transport with
`t.Restricts s h.subset`. The positions used for reduction are fixed for
$t$. The depth can be any rational number. No chart on $H$ is required.

## Rational projection

`Subsystem.coords_zero` extends a rational subgroup vector to the separable
closure. Naturality of the differential and the defining image condition
show that every omitted coefficient vanishes.

In the opposite direction `Subsystem.exists_projection` takes any rational
ambient vector, keeps its toral component and replaces each root coefficient
outside $S$ by zero. First lift the resulting geometric vector through the
differential using the image condition. To prove the lift fixed by Galois,
apply the injective differential. `Chart.smul_expand` computes the action
on the original and truncated expansions. The root permutation preserves
both $S$ and its complement by `Transport.Restricts`, so truncation commutes
with the action. The original vector was rational, and the truncated one
is therefore fixed. `Lie.exists_lieKernelMapLinear_eq_of_fixed` descends the
lift to $H$. Comparing expansions recovers the required tame coefficients.

## Lattices and comparison

`Coordinates.pullLattice` and `pullStrict` are the inverse images of the
ambient lattice and strict lattice along the rational differential.
`PullQuotient` takes their additive quotient, with the strict lattice
pulled back along the inclusion of the lattice. `Subsystem.pullReduce`
composes the differential, ambient reduction and projection to the grade
of $s$. Reinserting the omitted zeros recovers the ambient reduction by
`coords_zero` and `Transport.Restricts.mem_range_iff`. Injectivity of grade
inclusion and the ambient kernel criterion then give `pullReduce_zero_iff`.

To prove surjectivity, insert a prescribed grade into the ambient grade,
lift to the ambient lattice and apply `exists_projection`. Zeroing the
omitted coefficients preserves all lattice bounds. The toral and retained
root entries of the reduction are unchanged. This proves
`pullReduce_surjective`, so the first isomorphism theorem gives
`pullEquiv`. Finiteness follows from `finiteGrade`.

Given two such subgroups over the two fields, `pullCompare` composes the
equivalences through the same smaller grade. `pullCompare_mk_iff` inserts
both reductions into the ambient grade and applies the ambient comparison
criterion. Thus representatives correspond exactly when their differential
images do. The statement concerns the actual pullback lattices and their
quotients. It does not construct compact reductions for the subgroups.
