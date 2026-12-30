# One signed transfer row for a contracting sequence

Use the [signed absolute row](SignedAbsoluteRows.md) setting. In particular
$E/F$ is a finite normed extension of a characteristic-zero nonarchimedean
local field, with complete ultrametric norms and an involution over $F$.
For the signed twist $\theta$ of $G=\mathrm{GL}_{n+1}(E)$, the embeddings
$\iota,i$ identify $H,T$ with the fixed group and the skew matrices.
Use the conjugation action, a two-sided Haar measure $\nu$ on $H$, a
regular Haar measure $\mu$ on $G$, an exponential chart $e$, a unitary
additive character $\psi$ and the nondegenerate signed trace form $\beta$.
Write $d_x$ for commutator by $i(x)$ in Lie coordinates. Take the opposite
shift $i(z)$, $r=\dim\ker d_z$, $d_0=\dim(T/\ker d_z)$. The moduli are
$\delta=|2|_F^{\dim X+\dim Y}$ and $\tau=|2|_F^{\dim Y-\dim X}$ for the
moving upper and lower spaces. Assume `TwistedFibers` with factor $\delta$
on a set containing the chart target and a test $u$ on $G$ of integral one.

`SignedRayRowsStatement` chooses source Lie quotients $L_y$. For every
$y$ with separable twisted norm characteristic polynomial, $L_y$ gives
[full torus coordinates](SignedTorusCoordinates.md) at every twisted
conjugate of $y$.

Fix normalized transfer data $D$ representing the classes of $N$, indices
$\gamma_l$, scalars $t_l\in F^\times$ tending to zero and $v\in T$ with
$i(v)$ of separable characteristic polynomial. Write
$g_l(x)=\iota(e(t_l^2 x))$. Eventually all representatives $y$ at
$\gamma_l$ must have $y\theta(y)$ of the same characteristic polynomial
as $g_l(v)^2$. Use a row $B$ with points $b_j$ covering each $H$-orbit
in the matrix conjugacy class of $i(v)$ inside $i(T)$ once, with self-dual
centralizer masses one.

Fix a subset $S$ of its indices and one [factor ray](FactorRay.md) $Q_j$
per $j\in S$. Assume the following conditions for all sufficiently large
$l$.

* For $j\notin S$, $N(\gamma_l,g_l(b_j))$ fails.
* For each $j\in S$, there is a representative $y$ at $\gamma_l$ and a
  lift $p^{-1}y\theta(p)=g_l(b_j)$. For this lift take the
  [centralizer volume coefficient](SignedCentralizerMass.md) $m$ of the
  given measure at $y$ for $d_{b_j}$. Require pieces $R$ presented by
  $Q_j$ at $t_l$ with source quotient $L_y$ satisfying

  $$D.\mathrm{factor}(\gamma_l,y)=\tau m\,
    R.\mathrm{absolute}(\epsilon,\omega)R.\mathrm{targetLie}.\mathrm{root}.$$

The conclusion gives fixed weights $w_j$, zero off $S$ and equal on $S$
to the leading products of the rays. Their leading arguments are nonzero,
and the weights on $S$ have norm one under the properness and liftability
conditions of `FactorRay.Unitary`. Let $B'$ use weights
$w_j\sqrt{|\det' d_{b_j}|_F}$, with determinant modulo the kernel. For
each test $\varphi$ on $T$, eventually the transfer sum at $\gamma_l$ on
the tensor lift of the regular dilation of degree $d_0$ by $t_l$ equals

$$\epsilon(\omega.\mathrm{character})\frac{\sqrt{\tau}}{\sqrt{\delta}}
   |t_l|_F^{-2r} B'(\varphi).$$

This reduction uses the same Lie row for every test. The threshold may
depend on the test. It leaves the orbit matching, presentation of the
pieces and absolute normalization at the chosen lifts as hypotheses.
