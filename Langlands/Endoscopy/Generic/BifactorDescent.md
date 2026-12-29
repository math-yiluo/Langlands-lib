# Transfer factors in root and pairing coordinates

`BifactorDescentStatement` combines the [leading root product](RootProductDescent.md)
with [variation of inverse pairings](../SimultaneousTransfer/FactorVariation.md).
It gives two formulas over a nonarchimedean local field of characteristic
zero. Both use the same neighborhoods, chosen once per chart.

A `PairingChart` has a family $q$ of pairing terms on a topological space,
a marked point $a$, and a `PairingTerm.Variation` there. In the reference
complex the geometric class varies by cycles from a nonarchimedean group,
the resulting character is continuous and the parameter tends to one.
Adjoint maps and changes by boundaries relate these translated pairings
to the family. Write $Q_* = \Delta_{\rm imp}(q(a))$ for `Q.value`.
There is an open neighborhood $V_Q$ of $a$ such that if `Q.Displays V p`,
meaning that a `PairingRestriction` relates $q(t)$ to $p$ for some
$t\in V_Q$, then $\Delta_{\rm imp}(p)=Q_*$. If `Q.Liftable` holds, the
[point criterion](PairingPoint.md) on either cycle at $a$ gives $|Q_*|=1$.

There are also open neighborhoods $U_C$ of zero in the root charts.
In both formulas below, use `M.Displays U t` with $t\in F^\times$ for
the root product in question. The leading arguments are regular. Denote
the product on them by $P_M$.

* For a [bifactor](../SimultaneousTransfer/Bifactor.md) $B$ and a factor
  $\Delta$ satisfying its ratio identity, choose a reference $o$ with
  $|\Delta(o)|=1$ and compatible proper root charts there. Then
  $c=\Delta(o)/\Delta_{II}(B.\mathrm{roots}(o))$ has norm one. For
  every $x$ with root coordinates $M$ at $x$ and pairing chart $Q$
  displaying the relative term for $(x,o)$, one has
  $\Delta(x)=c P_M Q_*$. If the charts for $M$ are proper and $Q$ is
  liftable, $|P_M Q_*|=1$.
* For [absolute Whittaker data](../Tempered/WhittakerProductStatement.md)
  `p : Pieces F`, take $M$ for its root product, $I$ for the splitting
  term and $J$ for the invariant term. Put $L=P_M I_* J_*$. The reduced
  value equals $\epsilon(d.\mathrm{character})L$ and the absolute factor
  equals
  $\epsilon(d.\mathrm{character})L\,D_{\rm source}/D_{\rm target}$,
  where $D$ denotes `LieQuotient.root`. Here “absolute” distinguishes
  a normalized transfer factor from a relative one. The complex norm of
  $L$ is one if the root charts are proper and both pairing charts lift.

The norm assertions use [RootProductPhase](RootProductPhase.md). The
formulas require the specified charts, and their construction for a
particular endoscopic datum is separate. Identifying the leading product
with a particular Lie transfer factor, proving unit norm for the supplied
local constant and comparing orbital measures are also separate steps.
