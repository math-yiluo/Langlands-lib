# Cancelling the other terms of the stable period

Arthur, *A stable trace formula II. Global descent formulas*, §2, p. 28, cancels the terms with noncentral semisimple part after proving (2.9) for them. This module implements that step for the full extended residual expansion of (2.7) under explicit grouping and test hypotheses.

## Integration of a remaining label

`StableRemainder` supplies a stable base, a quotient sum, the corresponding plain orbits, and projected test expansions at one other label. Its central period agrees with the given period and the measures are transported along this equality. The family of rows indexed by global stable classes is required to have finite support. `StableRemainder.integrates` integrates their sum by applying the finite-support lemma to the products of coefficients with the test value, using the common multiplier one. This permits a zero test value. The matched descendant comparison changes the plain sum to the quotient sum. The quotient formula at the other label then gives its residual summand as the integral.

## The two finite sums

A `CharacterReduction.Partition.Complement` gives a finite set of other noncentral labels containing all nonzero admissible stable elliptic terms of this kind. It assigns the remaining terms of the translated expansion to their labels, allowing an unused term if it vanishes. It requires equality of the grouped translated sums with the geometric rows before integration. `upstairs` uses finite summation over fibres of this assignment. `downstairs` assumes an admissible projected test killing the other central evaluations and the noncentral assertions of Proposition 2.1. For a surviving summand, localization gives admissibility and the resolved system gives elliptic support. Proposition 2.1 forces the extended index to be stable. Hence the finite sum contains the whole remainder, with every included label different from the extracted one.

`cancels` sums the individual period identities and obtains `Partition.Cancels`. The group has simply connected derived group here. The matched descendant comparisons and (2.9) are required only on the noncentral labels of the complement. The hypotheses still require the geometric grouping itself and the stated central vanishing of the test.
