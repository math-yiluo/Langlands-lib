# Smooth approximation on a regular chart

`FiniteTestApproximationStatement` supplies the approximation used by
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, IX.8.7 (3)–(4), printed pp. 1131–1132 (PDF pp. 571–572).
Take an open set $s$ in Euclidean coordinates on the real torus quotient
and a complex $C^a$ function $\varphi$ with compact support contained in $s$.
There is a compact $K\subset s$ such that for each $\varepsilon>0$ there
is a smooth $\psi$ supported in $K$ with
$$
 \|D^j\psi(x)-D^j\varphi(x)\|\le\varepsilon
 \qquad(0\le j\le a,\ x\in\mathbb R^n).
$$
The norm is the operator norm of the real iterated Fréchet derivative.
Order zero includes the values. The approximations use Euclidean volume
and a smoothing kernel of integral one.

This is a general form of the support choice on p. 1132. If the continuous
discriminant is at least $d>0$ on the support, one can take $s$ to be the
part of the regular open set on which the discriminant is greater than
$d/2$. Taking errors tending to zero then gives the required approximating
sequence with a common lower bound on its supports.
