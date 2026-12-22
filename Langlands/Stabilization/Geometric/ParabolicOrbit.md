# The Weyl factor in the parabolic sums

Arthur, *A stable trace formula III*, pp. 22–26, passes from the sum over proper semistandard Levi subgroups to one surviving orbit in the proof of Lemma 2.3. This module gives that passage for `ParabolicTerms`. Its order calculation is the one-orbit version of the counting argument in `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight`.

## Coefficients

With the equality of the proper Levi coefficients $a^{L,\mathcal E}=a^L$ from the global induction hypothesis as an input, `differenceTerm` is the difference of the two summands. `FiniteAt` bounds the support of this difference by a union of finite sets. `sub_par_eq_sum` subtracts the finite-support sums and the outer sums with the original Weyl ratios. On the stable side `stableBlock` groups the full auxiliary terms for one Levi, retaining the rational coefficients $\iota(L,L')$ and the sum over the stable basis of each auxiliary group.

## Orbit calculation

For a chosen Levi $M$ and a finite group $W$ acting on the Levi indices, `OrbitOrders` records a subgroup $U$ fixing $M$ and the order identifications for $W$ and the internal Weyl groups of the conjugates of $M$. In the intended application $W=W_0^G$ and $U=W_0^M$. `relativeOrder` is the index $[\operatorname{Stab}_W(M):U]$, so identifying the relative Weyl group with the stabilizer quotient gives $|W(M)|$.

`orbit_weight` assumes the inner sum is constant on the orbit and zero off it. Restrict the sum to the orbit, where the ratio is $|U|/|W|$. The orbit-stabilizer theorem and the subgroup index formula give
$$
|W\cdot M|\,[\operatorname{Stab}_W(M):U] \, |U| = |W|.
$$
Consequently the total multiplier is the reciprocal of `relativeOrder`. The lemmas `sub_par_orbit` and `stablePar_orbit` apply the calculation to the two parabolic expressions. The action and order identifications, constancy on the orbit and elimination of the other orbits are hypotheses of this calculation.
