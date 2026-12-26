# The compact rational character of an inducing family

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.8, pp. 1078–1079, apply chamber inversion to a rational weighted
character. `RealInducer C` records the operator data needed for this step for
one elliptic inducing representation $\tilde\pi$ on $\tilde R$. Here $C$
models the compact bi-$K$-finite tests with a choice of Haar frame.

The real spaces $a=\mathcal A_{\tilde R}$ and
$m=\mathcal A_{\tilde M}\subseteq a$ lie in a common Euclidean root
space. `roots` is the ambient root set. The chamber sum uses $a$, while the
Arthur limit uses $m$. With $\lambda=\nu+2\pi i t$ in inner product
coordinates, the intended specialization is
$$
 J(f,\nu,t)=J^{\mathrm{rat},\tilde G}_{\tilde M}
   (\operatorname{Ind}_{\tilde R}^{\tilde M}(\tilde\pi_\lambda),f).
$$
`J` applies `IntertwiningFamily.rationalWeightedCharacter` to the integrated
operator `T ν t f` at `parameter ν t`, using `tr` for the trace. Thus
`auxiliary` is the sum of the rational trace family divided by the chamber
denominators before the limit through regular auxiliary parameters.
The parameter, intertwining operators, trace and integrated representation
are inputs. Their realization for a reductive group is separate.

The shift $\nu_P$ is `shift P (bound f P)`. In particular it can vary with
$f$, as required by the dependence of polar hyperplanes on compact types
in IX.5.2 (4)–(5). The weights are a smooth `Chamber.IsPartition`.
`Regular` requires `ChamberEstimates` for each test and chamber and actual
convergence of the auxiliary sums to `J` at almost every frequency on every
sufficiently deep slice for that test. The analytic hypotheses include a
holomorphic $L^1$ deformation, Schwartz slices up to null sets and an
exponential type bound along positive rays.

`compactJ f u` is the compact character of the inducing representation
twisted further by $2\pi i u$. It equals by definition
$$
 \int_a\sum_P w_P(X)e^{-\langle\nu_P,X\rangle}
    \int_a e^{-2\pi i\langle t,X\rangle} J(f,\nu_P,t+u)\,dt\,dX.
$$
The measures are the dual Euclidean volumes. `heights f` is the outer
integrand at $u=0$. `CompactRationalCharacterStatement` gives linearity
in $f$, smooth compact support of `heights f`, and the formula
$\int_a e^{2\pi i\langle X,u\rangle}\operatorname{heights}(f)(X)\,dX$
for `compactJ f u`. Almost everywhere vanishing of the original character
on the selected slices forces vanishing for all twists.

For two regular families `Relabels` requires a linear isometry $e$ of
height spaces, a bijection $q$ of chambers matching the weights, and, for
each $f,P$, one pair of compatible deep shifts $\nu,e\nu$ with
$J(f,\nu,t+u)=cJ'(f,e\nu,et+u')$ almost everywhere in $t$. The conclusion
is `compactJ f u` equal to $c$ times the second compact character at $u'$.
This gives the change of variables in IX.5.8 (i) for such identifications.
It does not classify inducing presentations or establish the spectral
comparison for any particular pair.
