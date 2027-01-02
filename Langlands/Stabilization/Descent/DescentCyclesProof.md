# Absolute twist cycles and the dimension bound

`Langlands.Stabilization.Descent.descentCycles` proves
`DescentCyclesStatement`. The geometric argument comes from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.6.1, pp. 376–379. The proof starts with a realized row and the given
positive-cost profile on a simple component of the second diagram. It
constructs the cycle data inside that row. The arguments with integral
lattices, periods and parity below give the intermediate root-system
calculations used in the formalization.

## Finding the factor and its cycle

Write $\theta$ for `W.twist`. The first lift of the chosen vertex is active,
so its restriction belongs to the integral span defining `W.reduced`.
Take $S$ to be its component for nonzero absolute Cartan pairings in that
set. Let $C$ be the union of the $\theta$-translates of $S$ and let $c$ be
the least positive return time of $S$. The proof uses `descentPartition`
for the partition into such cycles, their stability under Galois, and the
criterion that $\theta^n S=S$ precisely when $c\mid n$.

To propagate membership in $C$ across an edge, first transfer the nonzero
pairing to the first diagram. Transposition in the nonstandard triple gives

$$
b(x)\langle\tau x,(\tau y)^\vee\rangle
 = b(y)\langle x,y^\vee\rangle,
$$

and the scales are positive. The first pairing is a multiple of a sum of
absolute pairings by `Row.Realized.left_sum`. Some translate of the second
lift therefore pairs nontrivially with the first lift. Move both by the
same twist power to put the first in $S$. The other remains active because
its norm and restriction are unchanged. It belongs to $S$ by adjacency.
This proves `edgeSweep`. Following paths gives the whole simple component,
and one more pairing gives all roots in `signedComponent`.

If a Galois element preserves the simple component, `gal_left` shows that
the image of the chosen lift lies in $C$. The image cycle and $C$ then
share a root, so uniqueness in the partition gives equality. This proves
the stabilizer inclusion for the action on cycles by set image.

## Why the return moves a root

Two factors with a common root coincide. Thus for $a,b\in S$ a nonzero
pairing of $a$ with $\theta^n b$ forces $c\mid n$ (`returnDvd`). In
particular $c$ divides every root period on $S$. If $\theta^c$ fixed $S$
pointwise, every root in $C$ would have period exactly $c$.

Under this assumption a multipliable restriction (`Root.Short`) is
impossible on $C$. Move its lift into $S$ and use `Geom.short_iff` and
`RootOrbit.Twist.S_one_structure`. They give a positive half-period and
pairing $-1$ with that translate, contradicting `returnDvd`.

Now consider an edge between distinct simple vertices $x,y$. If the
partner at $x$ were short, `matched` and the preceding exclusion would
force the first lift there to be long. By `Geom.long_iff`, its absolute
root and coroot are each sums of two terms exchanged by the power of the
twist equal to its period. This follows from `root_pow_c`, `coroot_pow_c`
and `per_c` in `RootOrbit.Twist`. Every translate of the other lift is
fixed by this power. In either order the two terms contribute equally to
the pairing, giving an even integer (`evenLong`). Applying the same
argument to translates of the long root makes both ordered first-diagram
pairings even. The rank-two list of simple Cartan pairs forces both to be
zero, contradicting the edge.

The partner scale at either end is therefore one. By `Row.Realized.scale`
both vertex scales equal $c$. Path induction makes the scale profile
constant, including when the component has one vertex. `Profile.cost_eq`
for this identity profile and the given profile contradicts positive cost.
Hence the first return is nonidentity.

## Datum, base and order

Reflection in a root of $S$ preserves $S$. Indeed, the reflected root
still satisfies the integral span condition. It is unchanged for zero
pairing and otherwise still pairs nontrivially with the reflecting root.
`restrictDatum` restricts the indices and reflections while keeping both
ambient lattices and their perfect pairing. Reducedness descends along the
embedding of indices.

The sum of positive coroots gives an integral functional detecting the
ambient positive roots. `inducedBase` uses it to choose the positive
system on $S$. If all roots survive the centralizer reduction, every root
outside $S$ is orthogonal to $S$. Reflection in a root of $S$ then fixes
the outside roots, so the reflection criterion for simplicity identifies
the new base with the intersection of the old base and $S$.

The return $u=\theta^c|_S$ preserves the induced positive system and thus
permutes its simple roots. Any power acting trivially on them fixes every
root by the integral simple-root expansion. Hence the two permutations
have the same order and the simple permutation is nonidentity. Applying
`descentShape` to the connected datum gives the diagram, its order and
the adjoint dimension. The proof transports the numbering to the image
of the base among the ambient roots. The integral weight basis of the
root span identifies its rank with the base cardinality, so the mass of
$S$ is the stated host dimension.

## Lifts, pairings and rank

`assemble` uses all the cycles as the finite Galois set, with their
positive invariant masses. The partition gives mass $c$ times the host
dimension for $C$, generation of the restricted lattice of $S$ by its
active roots, and total mass equal to the mass of the reduced system.
This total is bounded by `A.X.dimSC`, with equality forcing every root to
survive.

`descentCopies` supplies representatives of the component orbit under
the stabilizer of $C$. By `gal_left` their first lifts belong to $C$, so
a nonnegative twist power moves each into $S$. Such a move preserves
activity and the restricted root and scaled norm coroot forming `prePair`.
For $a\in S$, the divisibility test for the period of $a$ at exponents
$cn$ is precisely the test that $u^n a=a$. Since $c$ divides the absolute
period, that period equals $c$ times the return length. This gives the
scale formula. In the full pairing sum for two chosen lifts only exponents
divisible by $c$ can contribute. Splitting into blocks of length $c$ leaves
exactly the sum over the return orbit, with the coroot scale unchanged.

For `rankCopies`, test the lifted restricted characters against the
scaled norm coroots indexed by **all** first-diagram roots, using
$\tau^{-1}$ to choose their lifts. The rows are the pairings of distinct
first simple roots. A relation between the restricted characters would
therefore give a combination of these simple roots pairing to zero with
every coroot. Its root form vanishes on itself, so the combination in the
root span is zero. Simple-root independence kills every coefficient.
Counting this independent family in the restricted lattice gives the
product of the copy count and the component size as a lower bound for
its rank.

Finally, saturation gives period one, so $C=S$. Equality in the budget
puts every absolute root in the partition. The stabilizer equality and
transitivity on cycles in `Reduction.Saturated` now give the stabilizer of
$S$ and coverage of all roots by its Galois translates.
