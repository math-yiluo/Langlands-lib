# Transfer inversion near a wall

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.4.4 (1)–(3), printed pp. 1044–1046, work in a neighbourhood
of zero in the torus Lie algebra for the real K-space Levi. In
`WallInversionChart` take `X` to be this neighbourhood and `regular`
the dense locus where $\exp(X)\eta$ is strongly regular in the Levi.
The central point need only be regular there. `base` is the strongly
regular reference point $X_0$.

On the strongly regular locus the columns `I` are the tagged rational
representatives indexed by $\dot Y^M(\tilde T)$ and `one` is the original
component and representative. The rows `J` index the elliptic pairs
above this class, with chosen lifts to the auxiliary groups. The
`KDiagram` rows use the factors of the given matching problem with
the measures in `KRegularRows`. Write $\Delta_{ji}(X)$ for `rowFactor`,
$r=d(\theta^*)^{1/2}$ for the common `rowRoot` and
$m_i(X)=[T[i]^\theta(\mathbb R):T[i]^{\theta,0}(\mathbb R)]$ for
`columnIndex`. The distinguished index $m_1$ is constant.

The geometric inputs from endoscopy are the transversals, constancy
of the indicated normalization data, equal cardinalities and separating
translations of I.4.9. `variation` uses the real stable conjugacy law
of Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Theorem
5.1.D(1), pp. 55–57, as in IX.4.4, p. 1046. For the fixed conjugators
the relative factors are constant in $X$. Equivalently each row of
factors changes by a common nonzero multiple from $X_0$. The real
transfer factor and torus diagram input belongs to endoscopy. The
statement assumes this law and matching on tests explicitly.

Write $\gamma(X,i)$ for the source orbital evaluation and $D_j(X)$
for `normalized`, the stable orbital evaluation on the transferred
test divided by $\Delta_{j1}(X)$. Set
$d_j(i)=\Delta_{ji}(X_0)/\Delta_{j1}(X_0)$. Then, on every test,
$$
 \gamma(X,1)=m_1|J|^{-1}r^{-1}\sum_j D_j(X),\qquad
 D_j(X)=r\sum_i m_i(X)^{-1}d_j(i)\gamma(X,i).
$$
The first identity holds also for continuous extensions of the
evaluations to the whole neighbourhood. This is the use of continuity
on p. 1045. Finally
$$
 |J|^{-1}\sum_j d_j(i)=\mathbf 1_{i=1}.
$$
The formulas are pointwise in the test, with no choice of extension
required for the second identity or for the finite average.
