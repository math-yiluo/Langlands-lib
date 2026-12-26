# The parabolic data for the modified perturbation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195, expand the product of the correction
family and the weight before integrating. The term of a parabolic
$Q=LU_Q$ involves Arthur's family in $L$ and the normalized constant
term $f_{Q,\omega}$. See also II.1.2, pp. 185–189, for Arthur's sums.

For `S : faces R a`, `faceLevi` uses the larger Levi of `X` for
the space of the face. `faceParabolic` selects the parabolic with
positive roots `S` in its height data. `PerturbationFace` records
the following choices and compatibilities.

* The Arthur data `D` in this Levi have roots `leviRoots R S.val`,
  the same central perturbation map and characters, compatible
  embeddings of the original twisted space and the same semisimple
  part of the point. The lower Jordan datum has its own Arthur
  correction.
* The Levi Haar measure satisfies the chart's Iwasawa formula.
  The inclusion identifies the two stabilizers used in the quotient
  integrals by a topological group isomorphism preserving their Haar
  measures. The character is trivial on $U_Q$.
* Each lower weight on the ambient quotient at $i(x)uk$ equals the
  corresponding `D.quotientWeight` at the class of $x$.

`character` restricts $\omega$ along $i$. `test` is the chart's
Schwartz–Bruhat constant term. With $j$ the twisted embedding and
$r_Q$ the chart's positive square root of the modulus, its value is

$$
 r_Q(y)\int_{U_Q\times K}\omega(k)f(k^{-1}j(y)uk)\,du\,dk.
$$

`sum` and `integral` use `arthurSum` and `arthurWeightedJ` on this
test with the specified quotient measure. At $y$ given by the lower
perturbation of the point, `Compatible` requires a positive $b$
such that the unipotent commutator pushes $du$ to $b^{-1}du$ for
every Levi conjugate of $y$, with $r_Q$ constant along those conjugates.
It also requires $D_G^{1/2}=D_L^{1/2}r_Q(y)b$, evaluated on the
respective perturbed semisimple parts for the discriminants.

`density` multiplies the ambient twisted orbit integrand by a single
lower weight. `correctedWeight` sums these weights with Arthur's
Levi coefficients. `FaceExpansion` is the pointwise identity, on
the ambient quotient, between the modified sum of weights and the
sum of `correctedWeight` over faces with coefficients $c'_Q(t)$.
This hypothesis isolates the family product calculation from
integration and has no test function argument.
