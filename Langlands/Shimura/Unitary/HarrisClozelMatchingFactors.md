# Combining matching factors

`IsMatchingFactor` at a finite place $v$ of the totally real subfield requires local constancy and compact support for the unitary test there and the division tests at the CM places above it. It also requires stable matching for each regular rational unitary element, using the product of those division tests. The rational prime in the matching relation is the prime below $v$.

Suppose each $v$ has its own family of division functions. `combineDivisionTests` selects at a CM place $w$ the entry of the family indexed by the place below $w$. Hence for a fixed $v$ the combined family agrees with the family at $v$ on every place above $v$. `finiteDivisionProduct_combineDivisionTests` applies this equality in each factor of the product. `isMatchingFiniteFamily_combineDivisionTests` deduces the finite family conditions over the selected rational primes from `IsMatchingFactor` at all places over them.

## Origin and proof

This gives a way to use the split and nonsplit chart results with `IsMatchingFiniteFamily` in `HarrisClozelExceptionalComparison`. A split division chart pair satisfies `IsMatchingFactor` for the specified pushforward measures under the two measure-preservation hypotheses. `splitPlaceConjugatePair` exhausts the two places where regularity is needed, and `IsSplitChartPair.matching` supplies stable matching. The split chart relation itself survives combination because both places lie above the same $v$. At a nonsplit quasi-split place there is only one place to consider. For a nonsplit chart pair with associated matrix functions, `IsNonsplitChartPair.regular` and `IsNonsplitChartPair.matching` give the factor conditions for the image measures.
