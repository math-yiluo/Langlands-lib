# From a residual character identity to the paired action on a proper Levi

`Langlands.Endoscopy.Tempered.MixedLeviActionStatement` isolates a step in the classical-group argument of AGIKMS, arXiv:2410.13504v3, Appendix D.2, pp. 181–182. The question is which extension acts after the normalized intertwiner of Theorem 1.8.1(1), p. 27. The calculation is derived from the conventions of §§1.7 and 1.10, pp. 24 and 29–30, and the use of a product test in Lemma 6.3.1, pp. 106–107.

## The data being compared

Take a `ProperInduction` with GL factors and a residual packet at `y`. The residual group is smaller and every displayed GL width is strictly below the ambient degree. The representation of the Levi is the external tensor of the entire GL product with one residual representative. A common lift acts by a continuous automorphism `θ` of the GL product and conjugation by `ε` on the residual group. For each residual class suppose given a parabolic operator with its actual extension over this lift. A nonempty packet then gives a GL extension. This formulation allows a signed permutation that exchanges different GL classes.

Fix any such GL extension `U`, with twisted distribution `Φ`, and a residual component parameter `s`. Assume the residual parameter is tempered with zero Arthur element and assume ECR2 on smaller tempered keys with the same group. In even orthogonal type `MixedLevi.Compatible` requires component tests, the prescribed component of `ε`, and a determinant action on packet occurrences with determinant intertwiners commuting with the shifted extensions. This covariance is an input to recovery from supported tests.

## Tests and conclusions

`MixedLevi.trace` sums over all residual occurrences with the Arthur weights and the reciprocal component index. The test on the residual factor is translated by `ε⁻¹` to cancel the shift. Assume there is **one** GL test with nonzero `Φ` on which the following holds for each supported residual test. There is a matching finite sum of tests with the product identity for that sum. When the sum has length different from one the tensor relation for that length is required as well. The single-test relation comes from the smaller ECR2 input.

The resulting product formula holds on every pair of tests without a support restriction. At each occurrence whose sign at `s` is constant on its class, the actual extension equals

\[
  \langle s, k\rangle\, (U\otimes \pi_k(\varepsilon)).
\]

This includes repeated occurrences with a common sign. The same formula gives the value of the self-intertwiner after the normalized operator. For `SignedResidualGeneric`, if the inducing subgroup contains the indicated residual axis with its character and `U` fixes the GL forms for the other axis, every inducing Whittaker functional is fixed. In particular the sign is applied before asserting invariance.

The result is conditional on the lift, the determinant compatibility where applicable, and the indicated transfer identities. It does not construct the local transfer, establish generic packet detection, or identify the generic summand of induction.
