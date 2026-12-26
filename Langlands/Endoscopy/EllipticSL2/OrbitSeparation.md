# Separation of regular orbital integrals by transferred characters

This is a consequence of orbital inversion and Fourier uniqueness for the quadratic tori in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75. `regularOrbitSetoid` identifies tests whose underlying functions have the same regular semisimple orbital integrals in the sense of `SameRegularOrbits`.

Choose an indexed family of nonsquares over the reals or a p-adic field. Suppose it meets every nonsquare class, so for each nonsquare $e$ some $e d_i$ is a square. Choose independently the torus Haar measures, additive character parameters and pinning parameters. `sameRegularOrbits_iff_real` and `sameRegularOrbits_iff_padic` identify equality of all regular semisimple orbital integrals with the conjunction of two conditions.

1. The regular elliptic stable integrals and the split regular orbital integrals agree for the two group tests.
2. At every listed index the ordinary transfers have equal integrals against all continuous torus characters, using $\int g\theta\,dt$.

The real group tests belong to `RealSheets.groupTests` and the p-adic ones to `SchwartzBruhat`. The equivalences use a common group Haar measure. The first condition includes all quadratic presentations, even if the second uses just one per square class.

For the forward implication the geometric stable sum is the sum of the two rational orbital integrals. The transfer formula is a multiple of their difference. Hence both sums and transferred values agree on regular points, and continuity and density extend the latter equality to the torus. Integration gives the second condition.

Conversely, `groupOrbit_eq_of_coefficients` uses separation of continuous tests by the character integrals to recover equality of the transfers. At every regular elliptic point, orbital inversion recovers the two rational integrals from the stable sum and this transferred value, since the local lambda factor is nonzero. Multiplication by the torus mass gives equality of the two ambient integrals. Finally `sameRegularOrbits_of_split_of_elliptic` passes from the selected presentations to all regular matrices and their compatible quotient measures. The two lemmas `trans_symm` express how tests preserving the same reference stable integrals satisfy the first condition with each other.
