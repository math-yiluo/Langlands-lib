# The residual factor on all intermediate Levis

`ArthurResidualLaws` is a consequence of the comparison argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196, especially the calculation after (2)
on pp. 195–196. It compares the actual perturbation sums of II.1.2(2),
p. 186, and II.1.5(1), p. 194. The splitting of the primitive
coefficient uses II.1.4(2), p. 192. Both sums use the same
`PointPerturbation`, hence the same character, square root of the
discriminant, orbit quotient measure and translated point.

Let $U$ consist of the nonzero restricted roots and $I$ of their
indivisible elements. Let $d$ be the projected split vector minus the
projected Arthur vector. Suppose that the positive strings from the
indivisible centralizer roots partition the centralizer roots and
that the torus characters respect positive integer multiples in $U$.
Near one off the root walls, the coefficient of **each** intermediate
Levi in the modified sum equals the coefficient obtained by multiplying
Arthur's family by the fixed family

$$
 c_P(i\Lambda)=\prod_{\alpha\in I,\ \alpha>_P0}
 \prod_{n\geq1,\ n\alpha\in U}
 \exp\left(\tfrac i2\Lambda(d(n\alpha))\log|n|_F\right).
$$

Here the chamber formula is restricted to roots of the intermediate
Levi. The absolute value is residue-normalized, the spectral coordinate
is imaginary and the half parameter is that of both root products.
The coefficient is the regular value at zero of the chamber sum for
the product family. The residual factor must be inserted **before**
taking this value.

`ArthurBalance` holds if the centralizer roots are all indivisible,
or if the two string hypotheses above hold and

$$
 \sum_{n\geq1,\ n\alpha\in U}\log|n|_F\,d(n\alpha)=0
 \qquad(\alpha\in I).
$$

Unit multiplicities suffice for the latter vanishing. Under
`ArthurBalance` the two perturbation sums agree near one simultaneously
for all tests. Their `limUnder` values agree, and convergence of the
modified point formula implies convergence of Arthur's sum to that
value. The example in the introduction to II, pp. 181–182, explains
the relevance of the residual term involving $\log|2|_F$.
