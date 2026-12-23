# Uniformity of individual weighted terms

Fix a local Lie family $U$, a regular parameter $b$, and a regular toral
representative $X$ of $b$. `LocalLieFamily.exists_nearbyDepth` gives a
single natural number $N$ for all the rational classes and all the
unramified stages in `NearbyDepth`. The comparison requires a compatible
splitting quotient and a `ScalarRealization` of $U$ at $b$. The orders
dividing the Weyl group order must have valuation zero. The new parameter
has a representative $Y$ satisfying `ToralMatch` at some $n\ge N$,
including its root depth condition.

Choose a diagonalizer for each ground field class. Apply
`Diagonalizes.nearby` to get a chart and a bound for that class, and take
a common upper bound using finiteness. In any scalar realization, the class
correspondence expresses an arbitrary upper representative at the scalar
parameter as a rational Levi translate of a scalar extension of one of
these ground field representatives. `ToralMatch.action` supplies the
equivariance needed for descent in its chosen chart. The jet condition
at $n$ implies the condition at the bound for that class. This gives a
partner over the extension field with the same integral locus.
`IntegralPair.of_stage` transports the pair to the specified upper model.
Translating both vectors by the same Levi element gives the required pair
for the chosen representative.

When the first upper parameter is represented by the scalar extension of
$X$, `NearbyDepth.exists_classEquiv` obtains the class bijection from one
such pair. `NearbyDepth.integralMatch` shows that every pair of classes
related by `ClassMatch` has the integral comparison. For a root, the
valuation of its pulled back value at $Y$ agrees with its valuation at
$X$. Preservation of both valuation inequalities under the closure
isomorphism gives the equality over the extension field. Thus
`NearbyDepth.unitTerm_eq` applies the individual weighted integral
comparison with the standard measures of the scalar realization. This
equality concerns the unit terms before insertion of character values.
