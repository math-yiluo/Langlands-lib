# The smaller elliptic case of the quarter-turn centralizer

This specializes the induction hypothesis of J. Arthur, *A stable trace
formula II. Global descent formulas*, §1, p. 15, to the shear contribution
of the rational quarter turn in (1.8) and (2.8). The global groups and
orbits use the hypotheses described in [ModelOrbit](ModelOrbit.md).

## The extended elliptic set

`DistributionBasis.exists_inverse_transfer` works for any distribution
basis. Write an invariant basis vector in the endoscopic basis of its
part. Applying the original coordinate functional gives $1$, so some
summand has both nonzero inverse coefficient and nonzero transfer
coefficient back to the original vector. Extending these two rows to
the full index types preserves those entries. If the original label
is elliptic, the intermediate label therefore belongs to the extended
elliptic set on the endoscopic side, and transferring back proves
`CoefficientFamilies.extended_of_elliptic`. Combined with elliptic
unipotent membership in the model this gives `modelIndex_mem_ΓEunip`.

## The dimension condition

The ambient derived group is the whole product. The derived group of
the [centralizer model](ModelComponent.md) is the second $SL_2$.
Projection to that factor splits its inclusion, which is closed since
the ambient group is separated. If the inclusion were an isomorphism,
the rational point $(t,1)$ would be in its image. Its first matrix would
be the identity, contradicting the upper right entry of $t$. The strict
Lie dimension inequality for a proper smooth closed subgroup of a smooth
connected affine group now gives `modelStrictlySmaller`.

## Comparison

`modelCase` takes the identity quotient on the centralizer, the trivial
central character and the specified tests, basis and coefficient family.
Assume the family of cases in `InductionHypothesis` contains `modelCase`.
The strict inequality above allows its elliptic comparison. Applying that
comparison at the extended admissible shear index proves
`modelIndex_comparison`. Under the conjugation compatibility hypothesis,
the two inner sum evaluations from `ModelOrbit` then give
`modelTerm_comparison`. The assertion concerns this one rational lift,
without any assumption of elliptic comparison for the ambient group.
