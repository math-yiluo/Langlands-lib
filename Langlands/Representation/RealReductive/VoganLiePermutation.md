# Symmetries of complementary weight multiplicities

`PermutesFamily s a` records that applying $s$ to each entry of $a$
amounts to a permutation of indices. If this holds for the disjoint sum
of two finite families and also for the first family, it holds for the
second. Indeed, for each value we can subtract the first multiplicity
from the total. The resulting equalities of fiber cardinalities produce
the desired permutation by combining bijections of fibers.

For a symmetric weight basis extending the adjoint weight basis of a
split Cartan in a finite dimensional complex algebra $Q$ along a Lie
homomorphism into $L$, `complementary_perm` gives invariance under the
root reflection group of $Q$. Apply `exists_perm_weightBasis` to the
action of $Q$ on $L$ and to its adjoint action, then cancel.

When $L$ is finite dimensional with central radical,
`complementary_neg` gives a permutation negating every complementary
weight. Here the full and compact permutations come from
`negates_ad_basis`. Use `exists_invariantForm_and_centerProjection`
to choose a nondegenerate invariant form. The determinant of its matrix
in the weight basis has a nonzero permutation term. Invariance forces the
two weights at every paired entry to add to zero, giving the required
permutation with all multiplicities. The split Cartan hypothesis on $Q$
implies central radical there by `IsSplitCartan.hasCentralRadical`.
