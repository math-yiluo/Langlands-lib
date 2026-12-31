# Root approximation from separation at the identity

`OutsideMultipliersStatement` gives a sufficient condition for the
approximation in [OutsideTrace](OutsideTrace.md). The application comes
from the real complementary places in Arthur, *The Endoscopic Classification
of Representations*, pp. 423–424, and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, pp. 240–241. The criterion is
an internal analytic argument using Stone–Weierstrass. Its formulation is
inspired by `HeckeData.SeparatesIdentity` in `Stabilization.Global.HeckeNonzero`.

Assume the measure is finite on compact sets and positive on nonempty open
sets. Suppose the space of roots contains a nonnegative continuous compactly
supported real function $h$ (viewed as complex valued) positive at $1$.
For every point of its closed support outside the given subgroup $K$, assume
there is a continuous real function that distinguishes this point from $1$
and whose pointwise multiplication preserves the roots. This leaves room for
a fixed compact open level away from the varied factors.

For each open neighbourhood of $K$ there is a nonnegative density of integral
one supported there and a root at $L^1$ distance strictly less than $1/2$
from that density. Neither compactness of $K$ nor separation between arbitrary
pairs of points is a hypothesis. The statement leaves existence of $h$ and
the multipliers for a particular Hecke space to the application.
