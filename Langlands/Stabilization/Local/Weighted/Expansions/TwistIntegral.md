# The two twist integrals in the restriction formula

`TwistIntegralStatement` formalizes the passage from pointwise spectral
inversion to the coefficient identity in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.2.6(1),
printed pp. 336–338. The input is a function $W$ of the quotient twist
and a family $J_\kappa$ of functions on the full imaginary torus, for a
fixed test and a fixed representation.

`TwistAxes` uses a measurable product parametrization of the full torus
by a quotient coordinate $q$ with lift $s(q)$ and a vertical coordinate
$u$ with image $i(u)$. Addition $s(q)+i(u)$ carries the two probability
measures to the probability Haar measure on the full torus. In the
application these coordinates come from the exact sequence of imaginary
twist tori on p. 337. The model coefficient is
`WeightedPadic.heightCoefficient` at height $x$. Its phase is
$e^{-\langle\lambda,x\rangle}$ in imaginary coordinates.

The subgroup $C$ models $D(F)_c$. The data record its positive volume,
the coset point $d$ and extensions of its characters. An average has the
normalization
$$
 \operatorname{vol}(C)^{-1}\sum_\kappa \kappa(d)^{-1} v_\kappa.
$$
The character index uses abstract homomorphisms to $\mathbb C^\times$.
The central covariance in `Inversion` uses a common finite-index subgroup
$N$ of $C$, corresponding to $q(U')$ on p. 336. It forces each contributing
character to factor through $C/N$. In the application $N$ is open, so
all contributing characters are continuous.

The remaining inputs are integrability of the phased model functions,
identification of the vertical phase using the projected height of $d$,
and the pointwise inversion identity on p. 337 after splitting the dual
of $D(F)$ and moving the vertical twist into the parameter on p. 338.
The conclusion gives finite support for the family and its coefficients,
integrability on the quotient, and equality of the twisted coefficient
with the normalized average of model coefficients. The representation
theoretic inversion identity and the product parametrization are hypotheses.
