# The maximal datum and its Weil section

`Langlands.Stabilization.Descent.ParticularDual.maximal` proves
[`MaximalStatement`](ParticularDual.md) directly from the matrix definition of
an endoscopic datum. For the given number field triplet $X$, write $L$ for
`X.base.L.group`, $W$ for `X.base.W` and $t$ for `X.dualTwist`.

Take the twisted element to be $t$ itself. Its left coefficient $tt^{-1}$
is the identity in the ambient dual. For the given $n>0$ with $t^n=1$,
the polynomial $T^n-1$ is separable over $\mathbb C$. Passing from the unit
$t$ to its matrix and then to its linear endomorphism preserves this power
identity. Thus a squarefree polynomial annihilates the endomorphism, which
proves semisimplicity in `semisimple_of_period`.

The subgroup `commutingGroup X` is
$$
H=\{(g,w)\in L\mid tg=gt\}.
$$
Commutation with $t$ is preserved by products and inverses. On $L$ the two
maps $(g,w)\mapsto tg$ and $(g,w)\mapsto gt$ are continuous, so their
equalizer $H$ is closed in $L$. The given homomorphism $\sigma$ produces
the continuous section $w\mapsto(\sigma(w),w)$ of $H\to W$ since each
pair belongs to $L$ and its matrix commutes with $t$.

The fibre over $1$ has matrix coordinates exactly `fixed X`, by the
definition of the ambient dual. This set contains $1$ and is connected by
hypothesis. Hence `IsPreconnected.connectedComponentIn` identifies it with
its identity component, as required by `EndoscopicDatum.dual_eq`.

Conjugation by $(t,1)$ fixes every element of $H$, so the actual cocycle is
the constant function $1$. The equality `X.a = 1` transfers the cocycle law
from `X.cocycle`, and the central element $1$ witnesses cohomology with the
prescribed cocycle. `GlobalEndoscopicDatum.ofDatum` restricts this witness
along every map in `X.base.localization`. It keeps $H$, $t$ and the actual
cocycle unchanged, giving both membership formulas in `Maximal X` and
retaining the specified section.
