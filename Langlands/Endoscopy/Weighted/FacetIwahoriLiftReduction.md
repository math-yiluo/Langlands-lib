# The homomorphism from the chart normalizer to the Iwahori–Weyl group

`IwahoriWeylLiftStatement` compares the rational normalizer with the
permutation group of `FacetIwahoriHecke`. The permutation convention
remembers the motion of the enlarged apartment, including heights on
rational characters, and fixes the complement of the positions.

For a chart $C$ with special position $v_0$, `Chart.splitNormalizer` is the
subgroup of rational points satisfying `Chart.NormalizesSplitTorus`. Specialness
supplies one maximal split torus in the chart torus. By
`Chart.normalizesSplitTorus_iff` in [FacetIwahoriFactors](FacetIwahoriFactors.md),
the predicate agrees with membership in the normalizer of the rational points
of this particular split torus. This gives closure under the group operations.

Assume `AnisotropicChartBoundsStatement` and the bounds on residue
characteristic and rank in `IwahoriWeylLiftStatement`. Suppose $C$ is normalized
by the specified words, realizes the transport $t$, and $v_0$ is a position of
$t$ special for $C$. Then `Chart.normalizerToIwahoriWeyl` sends each element
of `Chart.splitNormalizer` to the unique element of `t.iwahoriWeyl v₀`
that it lifts. It is surjective and its kernel is the subgroup fixing
every position in the sense of `Chart.Fixes`. This construction works
without a choice of inherited Levi or invariant metric.

## Proof of the comparison

`Chart.lifts_of_anisotropicChartBounds` proves existence of representatives
and existence and uniqueness of their motions under these hypotheses.
It uses `chartHeightImage` from [FacetChartHeightImageProof](FacetChartHeightImageProof.md)
and `subsystemBounds` from [FacetSubsystemBoundsProof](FacetSubsystemBoundsProof.md).

Choose the maximal split torus supplied by specialness. The linear comparison
`Chart.linearWeyl_factors` gives lifts of the linear Weyl motions about the
special point and identifies the action of each normalizer element fixing it.

For the translations use the chart of the centralizer constructed by
`Chart.Realizes.exists_minimalChart`. Its restricted transport has the same
translations as the ambient transport. Every one of its roots is minimal,
so the anisotropic bound theorem applies. The height image theorem identifies
the allowed directions with the heights of its rational points. Together
with the subsystem bound comparison, `Chart.Restricts.translation_lifts`
then gives both directions of the translation comparison. The rational
range of the chart embedding is precisely the centralizer of the rational
split torus.

Finally `Chart.lifts_of_factors` composes the lifts of generators, and in
the reverse direction factors each normalizer element into a special fixer
and a centralizer element. Uniqueness follows from detection of invariant
displacements by the geometric split bounds and the rational character
heights, as proved in `FacetIwahoriMotion`.

## The map and its kernel

The map chooses a motion for each normalizer element. The identity lifts
the identity permutation, and `Chart.Lifts.mul` composes lifts. Uniqueness
therefore gives both homomorphism laws and `Chart.normalizerToIwahoriWeyl_eq_iff`,
which identifies the graph with `Chart.Lifts`. Existence of representatives
gives surjectivity. Taking the identity motion in the graph criterion and
applying `Chart.carries_self_iff` gives the kernel calculation.

`iwahoriWeylLift_of_anisotropicChartBounds` specializes the comparison to
the chart, realization and special point in the inherited data. Its
conclusion is `IwahoriWeylLiftStatement`, conditional on
`AnisotropicChartBoundsStatement`.
