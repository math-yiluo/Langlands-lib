# From plane waves to height cutoffs

The theorem `heightLocalization` proves `HeightLocalizationStatement`. It
isolates the localization argument of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. I, V.1.2, pp. 468–471 and Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2, §6.4 (6), with
the spectral and topological hypotheses in `HeightLocalization`.

## The fixed-height functional

Fix $X$ and put $z=pX$. Fourier transformation of Schwartz functions makes
$C_f$ Schwartz and $\ell(f)=C_f(X)$ linear. Its continuity is assumed. In
the notation of `HeightModulation`, translation by $u$ in the argument
of $J_f$ contributes $e(\langle u,X\rangle)$ by `heightCoefficient_add`.
Including $c$ gives

$$
 \ell(\exp(i\xi\circ H) f)=\exp(i\xi(z))\ell(f).
$$

## Recovering smooth multipliers

First take $f$ supported in one chart. Consider the functional on ordinary
compact smooth tests of $B$ given by

$$
 T(g)=\ell\bigl(f\cdot g(H-z)\bigr).
$$

To verify continuity, take the compact image $K$ of the closed support
of $f$ in the chart. Write $w$ for $f$ in coordinates extended by zero.
The coordinate expression for $H-z$ extends from $K$ to a globally smooth
map using `exists_contDiff_cutoff_smul`. For each compact support bound on
$g$, `compactWeightedTestPullback` gives continuity of the pullback times
$w$. Extension by zero from the chart is continuous for `testTopology`.
Taking all support bounds gives continuity of $g\mapsto f\cdot g(H-z)$,
hence of $T$, since $\ell$ is continuous.

Choose a smooth compactly supported $\chi$ equal to one on $\{0\}$ and
on $H(\operatorname{supp} f)-z$. The eigenvalue formula and the shift by
$z$ give $T(\chi\exp(i\xi))=\ell(f)$ for every covector $\xi$. Hence
`compactLocalizedDistribution_eq_apply_zero_of_planeWave` gives
$T(\chi F)=F(0)\ell(f)$ for every Schwartz function $F$. Apply this to
$F(t)=\chi(t)b(t+z)$ for arbitrary smooth $b$. Both copies of $\chi$ are
one wherever the weight $f$ can contribute, so
$\ell((b\circ H)f)=b(z)\ell(f)$. The difference of the two sides is a
linear functional vanishing on tests in each chart. A smooth partition of
unity, via `ManifoldDistributionIsLocallyVanishingOn.isVanishingOn`, gives
the identity for all compact tests.

## Support and extension

For $pX$ outside $H(\operatorname{supp} f)$, choose a smooth multiplier
supported in the sense of its nonzero locus on the complement of that
compact set and equal to one at $pX$. Then $C_f(X)=0$. The inverse image
of the compact set by $p$ is closed, giving the assertion for closed
support. A compact smooth multiplier equal to one at $pX$ preserves
$\ell$. Thus `cutoffExtension` supplies the unique continuous extension
$L_X$. For each compact cutoff $b$, the identity between
$g\mapsto C_{(b\circ H)g}(X)$ and $g\mapsto b(pX)L_X(g)$ extends from
compact tests by density, since the first map uses a continuous coordinate
of the almost compact topology.
