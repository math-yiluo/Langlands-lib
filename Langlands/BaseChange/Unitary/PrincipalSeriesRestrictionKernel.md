# The kernel of restriction on Jacquet modules

This argument for spherical constituents (Labesse 1990, Proposition 6, pp. 523–524)
adapts the multiplicity comparison of `PrincipalSeriesLeviRestriction` to a Levi
induction which may be reducible. It uses only the Weyl filtrations of the two
full principal series, invariance of the half-modulus ratio, the unipotent
decomposition and surjectivity of restriction. The latter follows under the
hypotheses of `restrictIntertwining_surjective` in `PrincipalSeriesLevelExtension`.

`fullJacquetRestriction` applies `jacquetRestrict` to the identity map. A lift
before passing to coinvariants proves surjectivity. Let $K$ be its kernel.
The ambient character filtration induces one on $K$ by `HasCharacterFactors.of_injective`.
Additivity of trace, proved by restricting to $K$ and identifying the quotient
with the target, gives the ambient sum of characters as the sum for $K$ plus
the Levi sum. `weight_apply` expresses the latter with the ambient labels in
the image of the injective Weyl map. By linear independence of characters, a
weight whose entire fiber of labels lies in that image occurs zero times on $K$.

`eq_zero_of_restriction_kernel` also applies this conclusion to any equivariant
image of $K$. Its character factors come from the filtration on $K$, and a
nonzero eigenvector would give a nonzero generalized weight space and hence a
matching character factor by `HasCharacterFactors.exists_eq_of_weightSpace_ne_bot`.

Finally let $j$ map into the ambient induction and $q$ map out. If each $j(v)$
has the same restriction as some $z$ killed by $q$, then $j(v)-z$ represents
a class in $K$ with the same image under the Jacquet map of $q$ as $j(v)$.
Thus the Jacquet map of $qj$ kills every vector of any such weight.
This is `jacquetMap_eq_zero_of_match`.
