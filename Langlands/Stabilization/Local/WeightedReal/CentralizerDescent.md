# Induction and projection of the real centralizer product

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, p. 567 (3), replace the initial element by a
representative of its induced orbit at the projected height. The vector
identity behind this replacement is II.1.7, pp. 202–203 (11). In the
presence of a system of functions $B$, II.1.8, pp. 207–208 (7)–(10),
gives the corresponding scaled descent. `CentralizerDescentStatement`
is the calculation with those vectors and the products of II.1.9,
pp. 209–210 (3) and the following display.

## Inputs

Write $E=\mathfrak a_{M_\eta}$, $A=\mathfrak a_{L_\eta}$ and
$L=\mathfrak a_{\tilde L}$ in a common Euclidean model. The proof uses
$L\le A$. The scaled roots on $E$ form $T$, with vectors $\rho$ at $u$.
The vectors $\tau$ on $A$ correspond to a representative $u_i$ in the
induced unipotent orbit. The input `OrdinarySelections` is the hypothesis
on ordinary coefficients in `Weighted.ScaledRhoDescent`. For each nonzero
restriction $\alpha$ to $A$, select the roots restricting to integral
multiples of $\alpha$, including zero as a possible multiple. In the
auxiliary group for this selection one needs ordinary vectors satisfying
ordinary descent and comparison of the sums on each positive rational
ray with the scaled vectors at both levels. The statement does not
construct the auxiliary groups or verify those ordinary identities for
unipotent orbits.

## Comparison

First $\tau(\delta)$ equals the sum of the projections to $A$ of
$\rho(\gamma)$ over $\gamma|_A=\delta$, for $\delta\ne0$ in the image.
`rootsThrough` includes the distinct nonzero restrictions back in $E$,
and `vectorThrough` gives their vectors in the same coordinates. After
restriction to $L$ both routes give the same nonzero roots and the same
sums over each nonzero fibre. No assertion at the zero fibre is needed.

Consequently the two `centralizerProduct` functions agree for every base
and every positive set, with the same half spectral parameter. For the
real base $|\exp\langle\beta,H_L\rangle-\exp(-\langle\beta,H_L\rangle)|$
this gives equality of `centralizerLeviValue` as functions of the original
regular height. Here $R,a,K$ specify the ambient roots, the initial split
space and the upper Levi split space. The comparison holds for any such
parameters. The right side is independent of $u_i$ for all representatives
satisfying the inputs. This is an identity of projected values. Extension
by a limit as the original perturbation approaches the projected height,
as in II.1.7 (9)–(10), is a separate analytic assertion.
