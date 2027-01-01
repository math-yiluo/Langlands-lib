# The ordinary jump at a real wall

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.4.1, pp. 1025–1027, consider an elliptic torus in a Levi
with the character trivial on the fixed torus. At the wall the simply
connected group of the centralizer is split $\mathrm{SL}_2$. One moves
from its split torus to its anisotropic torus by a Cayley transform.
`RealWall` records the resulting coordinates, root, coroot length,
reflection, and Cayley map on symbols. `splitClass` indicates that the
stable class on the compact side has two conjugacy classes.

For a fixed test function use its ordinary weighted orbital integral
`I` on the split chart, for example `T.ordinary f` from
`RealKData.Torus`. `L` and `K` are the larger Levi values on the split
and compact charts. `W.modified I L` adds the term
$|\check\alpha|\log|\alpha(X)|L(X)$. The functions can be defined
arbitrarily away from the relevant open germs. `splitRay` and `compactRay`
apply the actual constant-coefficient differential operators before
restricting to the rays, using $C(U)$ on the compact side.

`RealOrdinaryJumpStatement` derives `JumpFormula` under the following
inputs from the one-group theory of real weighted orbital integrals.

* `ArthurWall.Boundary` includes the chamber limits of the modified
  split and oriented compact derivatives. It uses Arthur, *The local
  behaviour of weighted orbital integrals*, pp. 288–290, Lemma 13.1
  and the remark on p. 290. The difference of split derivatives at
  opposite points has the same limit as the compact derivative for
  $C(wU)-C(U)$ multiplied by $n_\beta(A_M)$. Chamber regularity on the
  compact chart is included separately for all symbols.
* `Normalization` is an explicit comparison hypothesis for applying this
  formula to the invariant twisted integrals. In the split chart the
  derivatives agree up to a common scale $p$ and a term continuous at
  zero, as needed for changes of logarithm by a smooth summand.
  In the compact chart the scale is $q$ on the right and $-q$ on the
  left. The measure comparison required here is
  $-p\,n_\beta(A_M)=2^{c(\eta)}\pi i|\check\alpha|q$.
  Mœglin–Waldspurger point out the normalization difference on p. 1027.
  Existence of such coordinates and comparisons for a given system is
  left to the one-group theory.

`WallLimits` specifies the right and left limits in that order.
`JumpPair` requires all four limits for each symbol, equal split limits
for even symbols and the difference of split limits equal to
$k$ times the right compact limit and $-k$ times the left compact limit
for odd symbols. Here $k=2^{1+c(\eta)}\pi i|\check\alpha|$.
The statement also gives the compact limits for any compact symbol
and projects the full formula to `RealWall.Jump` used in IX.8.2.
