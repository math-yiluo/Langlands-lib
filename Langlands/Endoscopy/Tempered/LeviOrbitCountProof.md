# Counting a Levi orbit by a character test

`leviOrbitCount` proves `LeviOrbitCountStatement`: when the full occurrences meeting the selected labels $A$ satisfy `ConnectedLevi.OrbitFibre` with index $n$, the total number of summands of all restrictions whose labels lie in $A$ is $n$. The proof computes this number as a sum of character values at one test function on the subgroup.

## The selecting test

The connected representations `C.rep` are irreducible, admissible and pairwise inequivalent. Apply `exists_twistedDistribution_test_values` with the identity automorphism of the subgroup, the identity operators and the prescribed values one on $A$ and zero off $A$. The compact open subgroups it requires come from `exists_compact_openSubgroup_symm_mem`. After `twistedDistribution_one`, the resulting test $f$ satisfies: the character of `C.rep j` at $f$ is one if $j \in A$ and zero otherwise.

## The trace of one restriction

For a full occurrence $b$, take the decomposition in `Summands` of its restriction into the representations labelled by `label b`. Its inclusions and projections resolve the identity, so `twistedDistribution_eq_sum_diagonal` with the identity operator writes the character of the restriction as the sum of the characters of the summands. Each diagonal block is the identity by the retraction property. Hence the character of the restriction of $b$ at $f$ is the number, viewed in $\mathbb C$, of summands of $b$ with labels in $A$.

## Reducing to the selected occurrences

The required identity of natural numbers follows from its image in $\mathbb C$ by injectivity of the cast. Split the sum over the full occurrences into those in `ConnectedLevi.hits` and the rest. The rest contribute zero, since none of their labels lie in $A$. The sum over the selected occurrences is the sum of the characters of their restrictions at $f$. The selected set is inhabited: $d \in A$ is a label of some occurrence, as every label occurs.

## The two cases

* Index one. There is exactly one selected occurrence, and its restriction is equivalent to `C.rep d`. By `Character.distribution_eq_of_equiv` its character at $f$ is the character of `C.rep d`, which is one because $d \in A$.
* Index two. The second part of `cliffordRestriction`, applied to the irreducible `C.rep d` and the selected occurrences, which are irreducible, pairwise inequivalent, contain `C.rep d` and are closed under the sign twist, writes the sum of their characters at $f$ as twice the character of `C.rep d` at `outerAverage c f`. Expanding the average, `Character.distribution_comp_automorphism` turns the value at the pulled back test into the character of the conjugate `(C.rep d).comp c` at $f$. This conjugate is equivalent to `C.rep d'` with $d' \in A$, so `Character.distribution_eq_of_equiv` and `isAdmissible_comp_continuousMulEquiv` give its value one. The total is $2 \cdot \tfrac12 (1 + 1) = 2$. The labels $d$ and $d'$ need not be equal.

## Dependencies

Besides the statement, the proof imports `CliffordRestrictionProof` and the character interpolation and diagonal trace results of `Langlands.BaseChange.TwistedCharacter.LinearIndependence` and `Langlands.BaseChange.TwistedCharacter.Exactness`. It uses no stabilization, local intertwining relation or co-tempered result.
