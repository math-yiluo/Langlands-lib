# The connected Levi transporter in the full even orthogonal group

`Even.fullClassifies` proves `Even.FullClassifiesStatement` by applying
`fullClassifies_of_special` to `classifies` and `fullGeometry`. The reduction
uses `fullParabolicStatement` to construct an auxiliary parabolic.
We use the coordinates and standard flags of [TitsEvenFull](TitsEvenFull.md).
The argument implements
the passage between components for the transporter in AGIKMS §1.7.

Write $M_s^\circ$ for the intersection of the given full Levi with the
special group. In these coordinates it is the special Levi for
`stableFlag s`. When the last cut is $m$, erasing the wing leaves the
connected Levi unchanged by `standardFlagStatement`, transported to the
matrix model by `standardParabolic_M`. Thus it is also the special Levi
for $s$ (`special_levi`).

## Determinant one

For $g$ in the special group, transporting $M_s^\circ$ onto $M_t^\circ$
is equivalent to the special group transporter condition. Indeed
conjugation by $g$ preserves membership in the special group, and the
Levi membership tests there agree (`incl_carries`). The readings in the
two groups agree as well. The `extended` field of the level plays no
role in `Levi.Relative`. In any factorization
$g=N(a)y$ with $y\in M_s^\circ$, the prescribed lift $N(a)$ is itself
special. This follows from the faithful reading and the existence of
the lift in the full group. By the component clause of `Frame.Transport`,
$a$ has even flip parity. Thus the two factorization predicates agree
for each $a$ (`incl_factors`), giving both existence and uniqueness from
the special classification.

## Determinant minus one

Let $w$ be the last sign change and let $t'$ be $t$ with the wing flipped.
The action $w$ is relative from $t$ to $t'$ and back by
`FullGeometry.flip_relative` applied twice. It preserves
positive type D coroots, interchanging the sum and difference for a pair
ending in the last axis. It commutes with the Galois action and takes the
level to the new level. With no wing the last level entry is zero.
With a wing, one of the two opposite roots maps to the chosen root and
the other to its negative, which accounts for the sign change.

Use the full standard parabolic of $t'$ as an auxiliary target. Geometry
supplies a rational lift $e=N(w)$ carrying $M_t^\circ$ onto $M_{t'}^\circ$.
Since $w$ has one flip, $e$ lies outside the special group. An isometry
has determinant $1$ or $-1$, so $eg$ has determinant one. The transporter
condition for $g$ is equivalent to the one for $eg$ with target $t'$.

The bijection of signed actions $a\mapsto wa$ matches the corresponding
factorization predicates. For relative $a$ the product formula `productLaw`
gives
$$
  e N(a) = N(wa) c,\qquad c\in M_s^\circ,
$$
where $c$ is the value at $-1$ of a split central cocharacter. Thus
$N(wa)^{-1}eg=cN(a)^{-1}g$, so membership of the remaining factor in
$M_s^\circ$ is equivalent on both sides. Relativity is also equivalent
by composition with $w$ in both directions. This proves `transfer`
and `reflected`, which transport the unique factorization for $eg$ back
to $g$. Only the connected Levi is transported in this argument, so
there is no further condition on the components of the two Levis.
