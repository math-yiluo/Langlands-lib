# Compact averaging of a relatively invariant unipotent measure

Arthur, *The local behaviour of weighted orbital integrals*, §5, p. 246,
describes the invariant integral on a unipotent orbit by averaging a
polynomial density over a good maximal compact subgroup. For its use in
the shift calculation of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–195, one needs the actual
quotient measure. `RaoOrbitStatement` states a derived measure lemma that
fixes its scale. The lemma allows a general relatively invariant measure.
This file gives no proof.

## Relative invariance

Let $M$ be a second countable locally compact Hausdorff group with a
two-sided Haar measure $dm$. Let $Y$ be a Hausdorff topological twisted
space for $M$, with Borel measurable space. For $p\in Y$ use the full
stabilizer $A=M_p$ and [orbit measures](../SimultaneousTransfer/Centralizer.md)
$m$ for $dm,A$. Take a closed subgroup $Q$ and a compact subgroup $L$
with $M=QL$, and a Haar measure $dl$ on $L$.

Let $E$ be a topological space with Borel measurable space, $\nu$ a
nonzero sigma-finite measure on $E$ finite on compact sets, and
$\xi:E\to Y$ a closed embedding. Assume that $\xi(x)$ belongs to the
orbit of $p$ for almost all $x$. Write $\sigma=\xi_*\nu$.
`OrbitCovariance` requires
$$
 (y\mapsto q^{-1}yq)_*\sigma=\Delta_Q(q)\,\sigma\qquad(q\in Q).
$$
Here $\Delta_Q(q)$ is the factor for pushforward of left Haar measure by
right multiplication by $q$. This condition concerns $Q$ alone, before
any compact averaging.

## Normalization

There are a measurable $r:E\to M$ and a real number $c>0$ such that
$r(x)^{-1}p r(x)=\xi(x)$ almost everywhere and
$$
  \big((x,l)\mapsto A r(x)l\big)_*(\nu\otimes c\,dl)=m.\nu.
$$
This is the quotient identity used in [the Levi average](RaoQuotient.md).
No value of $c$ is prescribed independently of the input measures.

To see the origin of this reduction, choose $r$ using a measurable
section on the orbit. For a nonnegative measurable function $f$ on $Y$,
$g\mapsto\int f(g^{-1}y g)\,d\sigma(y)$ transforms on the left by
$\Delta_Q$. Its [compact integral](../../Analysis/Local/CompactFactorizationRightModular.md)
is consequently invariant by right translations in $M$. The orbit map
from $A\backslash M$ is injective and has a measurable inverse on its
image. The averaged measure therefore gives a right invariant measure on
this quotient. For a compact set in the quotient, the possible $\xi(x)$
lie, up to a null set, in the compact set obtained by conjugating its
orbit image by $L$. Closedness of the embedding gives finiteness there.
[Uniqueness up to scale](../../Analysis/Local/QuotientInvariantComparison.md)
then accounts for the factor $c$.
