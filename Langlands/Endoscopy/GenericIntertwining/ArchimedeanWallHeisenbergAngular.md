# The angular inducing character of a multipliable unitary weight

For a `WeightChain` and a unitary twisted parameter $\phi$, `planeCharacter` constructs the character needed by `planeEquivalence` and `bracket`. Its value at $z\in\mathbb C^\times$ is the diagonal ratio $\phi(z)_{ii}(\phi(z)^{-1})_{jj}$, using the inclusion into the real Weil group. These are internal results about the restricted adjoint constituents in the normalization of AGIKMS, Appendix A.6.

The adjoint action on the $(i,j)$ entry scales by the ratio on this subgroup. Evaluating the composition law on the matrix unit $E_{ij}$ gives multiplicativity. The two matrix entries are continuous, and the ratio is nonzero. `complexCharacterData` supplies the integer weight and complex exponent of the resulting continuous homomorphism.

`ClassicalAdjoint.Parameter.unitaryAngular` precomposes with `realAngular`, which preserves the component and fixes the representative $J$. Boundedness passes to this parameter. Its inducing character is trivial on the positive real subgroup, so `exponent_zero_iff` gives `angular_exponent`. For $|z|=1$, `angular_weight` identifies the **original** ratio at $z$ with $z$ to the integer weight of the angular inducing character. The zero exponent assertion concerns the precomposed parameter.
