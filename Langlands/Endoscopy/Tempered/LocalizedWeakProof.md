# Weak comparison on a prescribed component of the global sum

`Langlands.Endoscopy.Tempered.localizedWeak` proves
[`LocalizedWeakStatement`](LocalizedWeakStatement.md). It chooses a global
index above the prescribed component and obtains **one nonzero scalar** for
all matching tests of the local pair and all supported matching tests of the
packet table. The summed comparison on the specified range is a hypothesis.

## Choosing the index

Write $x$ for the occurrence vector `P.p.component P.z`, $a_0$ for the
prescribed raw sign vector and $x_0=Q.\mathrm{project}(a_0)$ for its local
projection. Membership in `Signs.InSum` makes $x_0$ an element of the local
summation set. By [`packetSigns`](PacketSignsProof.md) there is an injection
`mark` from the local sign group into the full packet quotient. For any
$a$ and any occurrence vector $y$ with the corresponding class sums,
$\mathrm{mark}(Q.\mathrm{project}(a))=[y]$. Applying this also to $a_0,x$
gives

$$
 Q.\mathrm{project}(a)=x_0 \quad\Longleftrightarrow\quad [y]=[x].
$$

This is `Signs.AtPacket`. On an even orthogonal row the hypothesis on
`B.special` also gives $x\in\mathrm{family.plus}$ by the determinant clause
of `packetSigns`.

`Signs.Comparison` gives an index $i$ mapping to $x_0$ and Levi coordinates
$e$ on the global summation set with $e(i)=0$ and $j_0(e(y))=y-i$ for the
injective Levi map $j_0$. Choose a raw representative of $i$ by `A.onto`.
The equations `C.index` and `C.localize` and compatibility of the projections
show that reading the actual localized component of $i$ gives $x_0$.
The normalizer and semisimple squares now give `AtPacket` for both lifts.
Thus the finite place models and the real trace expansion apply at this $i$.
The connected lift hypothesis specifies the scope of the statement. Once
these local data are supplied, the proof needs no further calculation with
the lift representative.

## Tests for the selected component

[`simultaneousTests`](SimultaneousTestsProof.md) gives the factorization and
transfer properties of the comparison. In the coordinates $e$,
[`weakLeviTests`](WeakLeviTestsProof.md) gives injectivity of the coordinate
characters and coverage of the dual labels. For every tuple $t$ of real
tests, the tuple $v\mapsto\psi_v(t_v)$ realizes the product of the expanded
traces **simultaneously for every index**. This gives `RealizesLevi`.

At each retained finite place `operatorModel` combines `BlocksAt` with
`Model.hasFiniteTrace` on the actual operator carrier. The first part of
[`tableTrace`](TableTraceProof.md) identifies the operator value on the
image of $f$ with the table trace on the zero extension of the outer
average of $f$. At the distinguished place `testMaps` uses the second
part as well. The two ordered factor models, the product identity and
preservation of matching give `Realizes` there.

`detectEither` removes the average and produces a test with nonzero operator
value. For an equivariant block resolution it applies `TablePlace.detect`.
For a parabolic inside the identity subgroup it equips that open subgroup
with the restricted Haar measure and applies
[`twoCosetDetection`](TwoCosetDetectionProof.md). The trace is unchanged by
averaging, and the detecting test is itself invariant. The choice of
resolution is independent at each place. At an auxiliary place `detectAux`
uses only the nonvanishing conclusion.

## Why the scalar is common

[`tableWeakOfDetection`](TableWeakProof.md) uses local trace independence
and Levi isolation to separate the archimedean factors. In the resulting
[restricted comparison](RestrictedComparisonProof.md), fix auxiliary tests
with nonzero operator values and choose transfers. Let $A$ be the product
of their operator values and $B$ the product of their stable values at $i$.
For every matching local pair $(f,h)$, isolation gives

$$
 \mathrm{stable}_i(h) B = \mathrm{op}_i(f) A.
$$

Here $A\ne0$. Taking a detecting test at the distinguished place and a
transfer forces $B\ne0$. Thus the scalar in the direction of Appendix D.2
is $A/B$. Temperedness of the presented row gives $s_\psi=0$, so the table
component $x+s_\psi$ equals $x$. The support condition, using the plus
condition in the even orthogonal case, makes every allowed test the zero
extension of its restriction. The test maps and the unaveraged trace
identity therefore give the table equality with this same $A/B$.
`TablePlace.WeakWith.weak` retains just the supported table equality.

The proof uses neither final stabilization in the same degree nor the target
local intertwining relation or its co-tempered case. Local detection can
rescale operators by a nonzero Whittaker eigenvalue and undo that rescaling.
It requires no scalar-one conclusion. The [statement page](LocalizedWeakStatement.md)
gives the source locators for Arthur §6.4, Mok §7.4 and AGIKMS Appendix D.2.
