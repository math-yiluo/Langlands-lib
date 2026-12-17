# Uniform restriction bounds for unitary twists

`BoundedTwistRestriction` asks for a common norm bound on the $L^2$ classes of the restrictions of $\omega v$ to the compact group times the rational Levi quotient, for all unitary automorphic twists $\omega$.

Suppose $v=\chi u$ with $\chi$ another such twist and the restriction of $u$ in $L^2$. The restriction of a twist is continuous because its pullback along the quotient is continuous and its invariance follows from triviality on rational points. Thus the product with the restriction of $u$ is almost everywhere strongly measurable. Since both characters have modulus one, the restriction of $\omega\chi u$ is in $L^2$ with norm bounded by that of the restriction of $u$. In particular, `TwistedInducedForm.bounded` obtains this estimate in a `ChartL2` model.

`squareLocal_of_twisted_sum` handles the finite expansions that arise from shared scattering. Suppose $U_i(t)$ is represented by the restriction of
$$
  \omega_i(g)\sum_r b_{ir}(t)\sum_j a_{rj}(t)\psi_{rj}(g).
$$
For each $r,j$ choose representatives of the twists of $\psi_{rj}$ with uniformly bounded norms. Almost everywhere equality for finite sums and scalar multiplication identifies $U_i(t)$ with the corresponding linear combination. If the $a_{rj}$ are continuously differentiable and each coordinate family $b_{ir}$ satisfies `SquareLocal`, the product and finite sum estimates of `KPRankTwoSquarePairing` give `VectorSquareLocal` for $U$.
