# Restriction of the wall regularization to one parameter

This module relates a single grade of the wall normalization in AGIKMS v3, Appendix A.6, p. 151, to the pinned normalization for Theorem 1.8.1 in §§1.7–1.8, pp. 24–27. It uses the conventions of `ArchimedeanWallFamily` and `ArthurLine`. It assumes a continuation of the unnormalized operator, unitarity of the inducing representation, the height condition `HeightAlong H` and a wall regularization. It does not construct the continuation or prove regularization.

Take a section $\nu$ of evaluation on $H$, so that $\nu(z)(H)=z$. The section can meet the polar divisors of the original presentation. `tested_section` chooses an auxiliary affine transversal on which the denominators are generically nonzero. In a punctured neighborhood of each point the compact picture of the saturated operator on the given section equals that of the continued operator on the auxiliary line. Meromorphicity of the tested coefficients therefore transfers. `section_eq_scaled` uses the same argument for membership in the saturated wall domain. At nearby nonzero points the meromorphic scalar is analytic, so `normalized_eq_scaled` recovers the defining multiple even for imaginary parameters.

If $\nu$ is continuous at zero, the regularization gives continuous picture coefficients there and an isometry at the central point. This yields the final two conditions of `HilbertTests` after multiplication by any scalar continuous at zero. For one grade $A$, `pinnedValue` multiplies the regularized value by $\epsilon_A(1/2+z)$. This factor is entire and nonzero. Cancelling it against the denominator in `arthur` yields

$$\epsilon_A(1/2+z)\,\mathrm{arthur}(A,z)=(A.\mathrm{inverseArthur}(z))^{-1}.$$

Thus `pinned_section` gives the tests on the whole complex plane and the required scalar relation on a punctured neighborhood of zero. At zero the pinned value uses the regularized operator itself with the restored epsilon factor.
