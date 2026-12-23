# The two sums at a proper Levi in Proposition 10.3

This is a fixed-test step in J. Arthur, *A stable trace formula I. General
expansions*, §10, pp. 139–141. The coefficient case `A` represents a proper
Levi $M$, `Y` its enlargement from $V$ to $S$, and $g=f_M$ the constant term.
The test and the finite place sets are parameters. No bound uniform in the
test is asserted.

The datum rows use the proper representatives selected by `U` at $S$ (the
data unramified outside $V$) with their endoscopic weights. When $M$ is
quasi-split there is also the identity datum with weight one and index set
$\Delta(M,S,\zeta)$. The first value at $\delta\ell$ is
$r^G_M(\ell)g^E(\delta)$ with the transfer of (8.1) used for $r^G_M(\ell)$.
The second value, used for quasi-split ambient group, vanishes on every
proper datum. On the identity datum it is $s^G_M(\ell)g^E(\delta)$ for
$\ell$ in the stable class set. Both values are extended by zero off the
indicated products. The injectivity in `Indexed` ensures uniqueness of the
factors.

`LeviLevelRowsStatement` identifies the first sum, the inner sum of (10.13),
with the pairing of `leviEndoscopicCoefficient` with the invariant basis on
$V$. It identifies the second with the pairing of `leviStableCoefficient`
with the extended endoscopic basis on $V$. The latter coefficient sums over
$L^V_{\rm ell}(M,S)$ as in (10.11). Both pairings have finite support on
$g$. Neither the ambient Weyl ratio nor the subtraction in (10.12) enters
these two identities.

The hypotheses are the product transfer law and vanishing on nonproduct
rows, elliptic input support at $S$, the vanishing of Proposition 8.1 on
images of excluded data, and the stable part of Global Theorem 1 for the
smaller quasi-split group $M$ on admissible indices. Largeness of $S$ is
used through admissibility of the contributing elliptic products for each
of the two values. Finiteness is required for the ordinary product terms,
the proper terms and the identity terms in the first sum, and for the
stable evaluations by datum in the second. The last finiteness follows
from `LeviComparisonFormula` in the intended application.
