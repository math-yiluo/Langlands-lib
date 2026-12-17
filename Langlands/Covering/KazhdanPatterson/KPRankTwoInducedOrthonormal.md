# Local square bounds for orthonormal inducing forms

`InducedOrthonormal` requires the matrix of induced inner products of a family of sections to be the identity. By `inducedOrthonormal_of_basis`, this holds for a family representing any injectively indexed subfamily of a Hilbert basis of a subspace of the induced $L^2$ space. The proof applies `inner_eq_inducedInnerProduct` with the two vectors reversed, accounting for the induced pairing being linear in its first variable.

`InducedOrthonormal.localBessel` gives `LocalBessel` with respect to ambient Haar measure for square integrable inducing forms with this orthonormality. It uses a compatible Iwasawa measure on the Levi and a continuous nonnegative compactly supported coordinate weight $\beta$ of integral one. The group is equipped with the parabolic, Levi, radical, split component and projection data in the theorem.

To apply `localBessel_of_weightedGram`, choose $z$ with $\beta(z)>0$. For each point $x$ use the translated weight
$$
w_x(g)=\beta\big(H(g)+z-H(x)\big),
$$
where $H$ denotes the chosen height coordinates. The sections and the weight are invariant under the principal parabolic subgroup because it lies in the parabolic quotient subgroup. Absolute integrability follows from `integrable_inducedInnerProduct_integrand` and `quotient_weightedProduct`. The latter also identifies the weighted pairings on the discrete quotient with the induced inner products using the translated weight. By `inducedInnerProduct_shift` these are the original induced inner products. This supplies an identity Gram matrix and a weight positive at $x$ for every $x$.
