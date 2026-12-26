# Proof of imaginary translation for the chamber sum

`Langlands.Stabilization.Local.Chamber.chamberTranslation` proves the full
[`ChamberTranslationStatement`](ChamberTranslation.md). The argument follows
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.3, proof of (ii), printed p. 941 (PDF p. 381), where a change of
variables puts the factor $e^{\langle\mu,X\rangle}$ in front of each term of
the sum 1.3(1) and the finiteness of the sum in $X$ is seen to be independent
of $\mu$; and VIII.1.4, proof of (5), printed p. 943 (PDF p. 383), where the
relation
$J(\mathrm{Ind}(\tilde\pi_{\tilde\lambda+\tilde\mu}),f)
 =e^{\langle\tilde\mu,Y\rangle}J(\mathrm{Ind}(\tilde\pi_{\tilde\lambda}),f)$
is inserted in 1.3(1). The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Translation of monomials and of the contour

`Spectral.monomial_translate` computes a lattice coordinate of a translated
point: if $\ell$ is the chosen logarithm of $z$ and $\tilde\mu$ the chosen
representative of $\mu$, then
$$
\exp\bigl(\ell(x)+i\tilde\mu(x)\bigr)=z(x)\,e^{i\mu(x)},
$$
that is, the monomial at $x$ is multiplied by `phase x μ`.
`Spectral.translate_contour` compares coordinates of the two torus points
$\mathrm{translate}_\mu(\mathrm{contour}_\nu(t))$ and
$\mathrm{contour}_\nu(\mu+t)$: both coordinates at $x$ equal
$e^{\nu(x)}$ times `phase x μ * phase x t`, by `contour_monomial` and the
multiplicativity `phase_add` of the phase on the imaginary torus. A point of
`Torus` is its tuple of lattice coordinates, so the two points agree, although
the representatives of $\mu+t$ and of $\mu$ and $t$ used in the two
constructions may differ by a period.

`Spectral.coefficient_twist` then gives
$$
\mathrm{coefficient}(\mathrm{twist}_\mu\varphi)_x(z)
 =e^{i\mu(x)}\,\mathrm{coefficient}(\varphi)_x(\mathrm{translate}_\mu z),
$$
because the coefficient divides by the monomial at $x$, and at the translated
point this monomial carries the extra nonzero factor $e^{i\mu(x)}$.

## The termwise formula and eigenvalues

`Chamber.summand_twist` writes the integral of the twisted coefficient over
the contour at $\nu_P$ as $e^{i\mu(x)}$ times the integral of
$t\mapsto\mathrm{coefficient}(\varphi)_x(\mathrm{contour}_{\nu_P}(\mu+t))$.
Left invariance of the Haar measure (`integral_add_left_eq_self`) removes the
translation by $\mu$. The chamber weight $\omega_P(x)$ is unchanged, so
twisting multiplies the summand at $(x,P)$ by $e^{i\mu(x)}$. This is the change
of variables on p. 941, the phase $e^{i\mu(x)}$ playing the role of
$e^{\langle\mu,X\rangle}$.

`Chamber.chamberSum_eigen` assumes that the twist acts on $\varphi$ by a scalar
$c$. Then every coefficient, and hence every summand, is multiplied by $c$.
The scalar passes through the integral, the finite sum over chambers and the
lattice `finsum`; the last step is `mul_finsum`, which over $\mathbb C$ holds
without any finiteness of support since $\mathbb C$ has no zero divisors.
Apart from the translation invariance of the Haar measure used in
`summand_twist`, neither identity needs a hypothesis on the measure, the
weights, the shifts or the function.

## Finite expansion uniform in the twist

For the third assertion, `chamberTranslation` applies `chamberInversion`
with the given directions $w$ and the same family of shifts $\nu$ in both
places. Its first conclusion says that the set of heights $x$ for which some
untwisted summand $A_{x,P}(\varphi)$ is nonzero is finite; let $S$ be this
finite set. By `summand_twist`, for every $\mu$ a twisted summand at a height
outside $S$ is $e^{i\mu(x)}\cdot 0=0$. Hence the support of the lattice
function summed in `chamberSum` lies in $S$, the `finsum` equals the finite
sum over $S$ (`finsum_eq_sum_of_support_subset`), and substituting
`summand_twist` and factoring the common phase at each height gives
$$
\sum_{x\in S}e^{i\mu(x)}\sum_P A_{x,P}(\varphi).
$$
The set $S$ is defined from the untwisted summands, so it does not depend on
$\mu$.
