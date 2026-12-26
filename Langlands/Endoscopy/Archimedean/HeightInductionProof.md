# Proof of the induction formula for height characters

`heightInduction` proves `HeightInductionStatement` by restriction to the compact picture. The calculation implements the ordinary group part of the twist formula in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, for arbitrary complex parameters.

For each coordinate of the height, the exponential of its real part is a continuous positive real character. By `RealReductiveGroup.character_eq_one_of_mem_zeroGroup` this character is trivial on ${}^0G$. The real exponential is injective and the height has real coordinates, so the height vanishes there. In particular the height character $\chi$ is one on $K$, on the zero Levi and on the nilradical subgroup.

`Height.shift` pairs the parameter with the height along the split exponential. The resulting function of the split variable is continuous and additive, hence real-linear. Decomposing each element of the inducing subgroup into its Levi and nilradical factors, then splitting off the zero Levi, gives the right covariance of $\chi$ with this exponent $\mu$.

By `normalizedInductionSpace_eq` the two compact pictures agree inside the same $L^2$ space. The isometric identification $e$ therefore agrees with the multiplication operator for the constant function one. On $K$ the multiplier $k\mapsto\chi(k)$ equals one, while $k\mapsto\chi(g^{-1}k)$ equals $\chi(g^{-1})$. Applying `normalizedInductionRep_inductionMul` gives
$$
I_\nu(g)e x=\chi(g^{-1}) e I_{\nu+\mu}(g)x.
$$
Multiplication by $\chi(g)$ yields the asserted identity.

Finally, `commutingOperators_equiv` conjugates bounded operators by $e$. On testing the commutation equation on a vector of the form $ex$, the same nonzero scalar occurs on both sides. Cancellation gives equivalence of membership in the two commutants, so the linear equivalence by conjugation restricts to the required subspaces.
