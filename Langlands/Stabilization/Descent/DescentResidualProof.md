# The finite exceptional set and recovery from singleton fibres

`descentResidual` proves `DescentResidualStatement` at one index $j$.
It uses the localization sums of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VII.1.12(i)–(ii), pp. 772–774,
for the reduction in VII.3.5(ii) and the recovery in VII.3.6,
pp. 792–794.

Under the rational and endoscopic localization hypotheses,
`parameterLocalization` expresses each of the invariant and endoscopic
coefficients of a local stable class $O$ as a sum over
$\{x\mid\operatorname{loc}(x)=\chi_V(O)\}$. Both families have finite
support there. For a quasi-split inner host the same theorem gives
equality at every parameter by the principal datum convention. In all
other cases `Reduction.away` supplies equality at nonexceptional
parameters.

`CentreCompatibility.finite` gives finiteness of the exceptional product
set. Its inverse image `classes P j` is finite by `chiV_injective`.
For each exceptional $x$, the realization clause of `CentreCompatibility`
gives a class $O$ with $x$ in its fibre. Injectivity of $\chi_V$ makes
this class unique. By `CentreCompatibility.rigid`, the localization of
$x$ is exceptional and every parameter with this localization equals $x$.
Thus $O$ lies in `classes P j` and its entire fibre is $\{x\}$. Each
sum evaluates to its sole entry.

If no exceptional parameter in a given fibre contributes a nonzero
difference, the two summands agree throughout the fibre and the
sums agree, including for an empty fibre. In the other direction,
a nonzero exceptional difference survives in the singleton fibre.
This proves the exact support test and hence equality outside
`classes P j`. It also shows that equality at every parameter implies
equality on this finite set. Conversely, equality on the set gives
equality at each exceptional parameter by the singleton evaluations,
completing the comparison at $j$. The spectral argument establishing
class equality on the remaining set occurs separately in X.8.5(1),
p. 1247.
