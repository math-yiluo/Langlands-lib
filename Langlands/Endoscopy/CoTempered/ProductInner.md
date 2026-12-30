# Building an inner intertwiner from a product factor

`ProductInnerStatement` constructs the inner family used for induction in
stages. Let $S,T$ be refinements of an outer parabolic with Levi $L$ and
fix an identification $\theta:L\simeq H_1\times H_2$. Let $X_z,Y_z$ be
product models for the two inner inductions of a smooth family $\pi_z$
and its pullback via the specified Levi isomorphism. The maps from the
tensor product of inducing carriers to the common carrier are fixed and
equal for both models. The theorem treats both choices of a moving factor.

For a family of intertwiners $J_{1,z}$ on the first factor, with the
second factor fixed, there exists a family of inner intertwiners $J_z$
satisfying
$$
 J_z X_z(f\otimes g)=Y_z(J_{1,z} f\otimes g).
$$
Here $X_z,Y_z$ stand for the equivalences on sections. The same family
has the following two properties.

* Suppose $L=P_{S,\mathrm{inner}}H$ for a subgroup $H$ of $L$ and
  $\theta(H)$ projects into $K$ in the moving factor. Then
  `FactorFlatTests` on $K$ and $\Omega$ implies `InnerFlatTests` on $H$
  and $\Omega$. Flat sections on the moving factor tensored with fixed
  sections span all flat families, by uniqueness of extension from $H$.
* At any parameter $z$ and multiplier $r$, the Weyl integral formula at
  the identity for all source sections in the moving factor gives the
  corresponding inner formula at the identity. This requires the
  representative and target radical to lie in that factor with the
  specified coordinates, a continuous homomorphism realizing the factor
  Levi action there, and a measure-preserving measurable equivalence of
  Weyl quotients compatible with those radical coordinates. Inserting the
  fixed value of $g$ carries the weak integral through this equivalence.

For the second factor the tensor formula is $Y_z(f\otimes J_{2,z}g)$
and the projection and radical conditions use the second coordinate.
The construction uses tensor products of representations, the compact
restriction principle and linearity of smooth weak integrals. It requires
no independent analytic continuation of the inner intertwiner.
