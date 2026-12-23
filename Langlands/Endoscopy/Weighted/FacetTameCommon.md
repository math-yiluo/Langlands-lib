# Common Lie grades and compact reductions at tame positions

`TameCommonFacets C E w t e` records data simultaneously for all fixed
rational positions. It organizes the normalizer comparison of Waldspurger,
*Changement de caractéristique et intégrales orbitales pondérées*, §§1–3,
with the graded spaces and facet changes of *Endoscopie et changement de
caractéristique*, §§2.1–2.4 and 2.10. There is no orbital weight in the
data or in the comparisons below.

The charts use one ambient system of simple words `w` and realize one
transport `t` over the common residue field. The positive denominator `e`
is prime to the residue characteristic and works for every shift and
every finite coordinate valuation on either rational Lie algebra. The
weight action has finite image. At each fixed position all grades are
finite. The lemmas `left_range` and `right_range` apply `descent` to the
two realizations and identify both leading images with the same grade.

At each fixed position with tame root values, `model` gives two full
compact reductions to the same finite group with compatible actions in
all degrees. It also supplies the graded comparison and nilpotent support
of `FacetModel`. `TameCommonFacets.atAdmissible` chooses this model for any admissible pair
using `Transport.Admissible.tame_roots`, since the position takes
prime-integral values on every character. This covers the positions of
*Endoscopie et changement de caractéristique*, §§2.2 and 2.7. Choices at
different positions need not be canonical.

## Construction from normalizer products

`of_charts` assumes the descent and denominator statements in each field,
the first weight image statement, `TameCommonModelStatement`, and the
good-prime and rank bounds. Descent gives the coordinates and finiteness.
`Chart.Coordinates.common_grid` combines the two denominators. Choose a
full model for each fixed position with tame root values using the given
normalization and realizations. `of_matched` first uses `PinnedInitialStatement` on paired
normalizer products. Its expansions give the normalization directly and
the conclusion retains both character formulas and the identification of
simple roots.

`compareQuotient` composes the first quotient equivalence with the inverse
of the second. Two classes correspond exactly when their representatives
have equal reductions. For positions with tame root values, `compare_smul`
applies the equivariance formulas to show that this relation is preserved
by any two compact elements mapping to the same residual element.

## A shared change of position

`upper` uses `FixedEndpointStatement` once for the common transport. The
endpoint grid works for every admissible starting position and depth.
`PullbackStatement` on both fields yields `ClosureAt` for the same endpoint,
including when the upper depth is only approached inside the cell. Thus
`ClosureAt.test_eq` uses a single finite test on that endpoint grade.

`nearby` uses `NearbyStepStatement` to choose one positive step below any
prescribed positive bound, before choosing a weight-two vector. Both
pullback statements apply to the resulting cell closure in the reverse
direction. Their `MoveAt` conclusions give the two `MoveAt.test_eq`
identities for the same higher-weight coset and nearby singleton.

## Restriction

`subsystems` takes actual connected reductive subgroups meeting the
same-torus and Lie image conditions of `Chart.Subsystem`, with the same
set of retained roots. Assume the two subsystem and descent statements,
`TameCommonModelStatement` and the same prime and rank bounds. The two
transport restrictions coincide by uniqueness. The original denominator
still works because shifts and weights restrict and every retained
coordinate is an ambient coordinate of the included vector. The word
normalization also restricts. Descent gives the common grades at all fixed
positions of the smaller transport, even if the ambient transport does
not fix them. The full reductions there require tame values only on
the retained roots. The coordinate
comparisons give the lattice, strict lattice and leading-term formulas
and allow `Chart.Coordinates.Restricts.pullback_test` for both fields with
the same grade inclusion. No identification of the residual groups of
the ambient group and the subgroup is required.
