# Unramified base change via integrated actions

Fix a chart at an unramified rational prime, a spherical base-change homomorphism, and Haar measures on the local unitary group and the division groups at the CM places above the prime. Take an irreducible admissible unitary-group representation $τ$ and smooth division-group representations $ρ_w$ obtained by split local transfer of the general linear realizations $π_w$.

`isUnramifiedBaseChange_iff_integrated` characterizes unramified base change from $τ$ to the family $π$ by the following conditions.

* The unitary chart level fixes a nonzero vector in $τ$.
* At every $w$, the inverse image of the integral general linear group under the chart fixes a nonzero vector in $ρ_w$.
* `HasIntegratedBaseChangeScalars` holds. For each $w$ and each standard index $i$ there is a complex scalar $z$ such that the integrated action of `unitaryStandardTest` at $(w,i)$ is $z$ times its action at $(w,0)$ and the integrated action of `splitStandardTest` at $i$ on $ρ_w$ is $z$ times its action at zero.

## Origin and proof

The criterion follows from `isUnramifiedBaseChange_iff_common`. On the unitary side, `unitaryStandardTest_zero` identifies the reference test with the subgroup indicator. The comparison `scalar_iff_integrated` then gives `unitaryStandard_integrated`. On the division side `splitStandard_fixed` transfers the fixed-space condition, and `splitStandard_integrated` transfers the scalar identity from the standard automorphic operator. Substitution for each place, index and scalar proves both implications. Each comparison uses the same Haar measure at indices $i$ and zero, so it requires no normalization of that measure.
