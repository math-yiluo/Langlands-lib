# Induction of the orbital logarithmic coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.10, pp. 296–299, compare the coefficients of II.3.2(5) on a geometric
distribution $\gamma$ on $\tilde R$ and its induction to $\tilde M$.
Fix Haar measures throughout. In `induceAt`, $r$ is the constant term
from the tests on $\tilde M$ to those on $\tilde R$. Preservation of
vanishing on the indicated semisimple fibres allows its transpose $P$
to act on `geometricAt`. The bases $B,C$ stand for the normalized orbital
integrals of those fibres, in this order.

`rhoValue` multiplies the $i$th basis element by the indicated scalar,
extended linearly. With the signed logarithmic class sum as scalar this
is a distribution-valued representative of $\rho_J(\gamma,a)$.
`RhoValueStatement` identifies the germ of its evaluation on every
restricted test with the evaluation of `rhoJ` or `rationalRhoJ` on
that test. This allows the torus homomorphism to be applied directly
to the explicit representatives. Restriction of arbitrary almost
everywhere germs to a subtorus would require a separate justification.

`RhoInductionStatement` includes this identification and the identity

$$
\rho_J^{\tilde G}(P\gamma,a)=
\sum_L\sum_{r_*J'=J} d_R^G(M,L)\,
 P\bigl(\rho_{J'}^{\tilde L}(\gamma,a)\bigr).
$$

Here $r_*$ denotes restriction of characters, and $a$ on the right is
evaluated in the larger torus by `torusMap D.M`. Only complementary
Levis occur. Each has at most one contributing lattice. The weights use
the signed Euclidean volumes of II.3.2(5), with the same normalized
coroots as in `ClassInduction`. The integral identity holds pointwise
on the chosen total representatives. The scaled version on p. 299 holds
near one in common numerator coordinates with positive denominator $N$.
Both give the asserted formula in general position.

This is the implication from the orbit calculation in II.3.10. For each
$B_i$, the orbit projection relation of II.1.7(11) and the coroot and
basis conditions of `OrbitProjection` are assumed for every $C_j$ in
the support of $P B_i$. Verifying these conditions and the constant
term hypotheses for specific groups is separate.
