# The geometric norm and the determinant of the twist

The coordinates come from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.1.8, pp. 11–12, I.1.10, pp. 13–14 and
I.2.4, p. 35 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
Here $H=G'$ denotes the endoscopic group before auxiliary extension.

## Geometric classes

Work over an algebraic closure. Use the two split pinnings and choose origins
$e,e'$ for the twisted centers. In `NormChart` the adjoint action of $e$
preserves the source pinning, inducing an automorphism $a$ of its torus $T$.
The action of $e'$ is trivial on $H$. The torus map $\xi:T\to T'$ is
surjective on geometric points with kernel $(1-a)T$. For application one
must take corresponding origins in the twisted centers and the map supplied
by the endoscopic datum. The conditions above alone do not identify those
choices or assert their Galois compatibility.

`Related` asks that a common $t\in T$ give representatives $te$ and
$\xi(t)e'$ of the two geometric conjugacy classes. `WeylCompatibility`
requires that every target normalizer action lift, on these coordinates,
to a source torus action by conjugation fixing $e$. This expresses the
part of the inclusion $W^H\subset W^a$ and the representatives in the
stabilizer of $e$ needed here. `NormClassStatement` asks for uniqueness
of the source geometric class for a given target point under this hypothesis.
Indeed one expects to replace a target conjugator by a normalizer element,
lift its action, and then remove the discrepancy in $(1-a)T$ by torus
conjugation. No uniqueness of the target class over a source class is required.

`Strong` tests for a strongly regular geometric representative on the source
side using the [centralizer model](Source.md). `NormData` uses base change
to test both predicates on rational points. A strongly regular target in
this sense can have an empty row of rational source matches.

## Measure coefficient

`twistDet` is the determinant of $1-da$ on the quotient of the Lie algebra
of $T$ by its fixed subspace, as in [movingDet](AlgebraicOrbit.md).
`NormDetStatement` asks for descent of this scalar to a nonzero element
of the ground field in characteristic zero when the twist has finite
geometric outer order. The reason to expect this is that a power of the
pinned action is inner and normalizes the torus. Its action there has finite
order by finiteness of the Weyl group. The differential of the torus action
comes from the integral cocharacter lattice, and finite order in characteristic
zero makes the induced moving determinant nonzero. `NormData` stores the
descent and nonvanishing. Over a nonarchimedean local field `twistRoot`
takes the positive square root of the residue-normalized absolute value and
embeds it into the complex numbers. This is $d(\theta^*)^{1/2}$ in the
transfer sum, separate from the orbital discriminant at each point.
