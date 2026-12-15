# Transport from common rational references

`similitudeMeasuredCentralizers` proves `SimilitudeMeasuredCentralizers`.
First restrict the full adelic isomorphisms from
`similitudeAdelicCentralizerComparison` to the norm-one sections.
The centralizer in a subgroup identifies with the intersection of that
subgroup with the full centralizer. For a principal target, the rational
points correspond under this restriction. Pushing forward any Haar measure
on the source gives a measure with `SimilitudeMeasuredTransport`.

The main compatibility concerns a change of reference from $g$ to $u$,
two stably conjugate rational elements. Compose the inverse of the
comparison from $g$ to $u$ with the comparison from $g$ to the desired
target. To test its action over a coefficient algebra $S$, first extend
that algebra to $\overline{k}\otimes_k S$. There the geometric conjugator
from $g$ to $u$ is available. Its image under the inclusion followed by
the given conjugator from the diagonal image of $u$ to the target norm
is a conjugator for $g$. Applying the two action formulas proves the
composite formula. Injectivity of scalar extension on regular function
values descends the equality to $S$. Functoriality of pushforward gives
the corresponding measure identity.

For each target point, consider the set of rational trace representatives
whose fibre contains it. If that set is empty, choose an arbitrary Haar
measure. Otherwise choose a reference as a function of the set alone and
transport its centralizer Haar measure. For any representative $u$ in
the set, the set equals the one indexing the principal point of $u$.
This follows place by place from transitivity of stable conjugacy and,
in the norm case, reflection of stable conjugacy by the Weil unit.
The two choices therefore use the same reference. Stable conjugacy of
the two rational parameters follows from stable conjugacy at a finite
place by `isSimilitudeAdelicStableClass_rational_iff`. The change of
reference argument now gives the required transport for $u$.
