# Rational fibers of matching rows in a Levi

The geometric ingredients come from Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.1.8 pp. 11–12, I.1.10 pp. 13–14,
I.2.4 pp. 34–35 and I.3.3 p. 60
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The rational orbit descent statement below isolates the geometric step
needed to use the restricted factors in the two finite matching sums.

## The fiber over a geometric class

Write $\bar G$ for base change to an algebraic closure and let $p$ be a
point there in the twisted chart. `InvariantClass` requires each field
automorphism over $F$ to take $p$ to a geometric twisted conjugate. In
scheme notation we precompose the morphism to $G$ by the induced morphism
of spectra. `rationalFiber` consists of the strongly regular $F$-points
whose images are geometric conjugates of $p$.

For a [matching row](MatchingRows.md), `NormData.locus_eq_fiber` identifies
the locus with this fiber for any geometric source point related to the
projection of the row index. One direction applies `NormClassStatement`
to two geometric matches. The other composes the conjugation in the
[geometric chart](GeometricNorm.md) with a conjugator to the rational point.
This argument does not require a rational match to exist.

## Descent through a Levi

For [Levi coordinates](LeviCoordinates.md), extend the inclusion of twisted
spaces $j(m)=i(m)z$ to the algebraic closure. `LeviClassDescentStatement`
asks for the following in local characteristic zero. If the geometric
Levi class of $p$ is invariant and $p$ and $j(p)$ are strongly regular,
then $j$ carries the Levi fiber into the ambient fiber, every rational
ambient orbit there meets the image, and ambient rational conjugacy
between image points implies rational Levi conjugacy of their preimages.
A route to surjectivity is to transport the Levi and a pair of opposite
parabolics to a rational representative in the ambient class. Invariance
of the Levi class and containment of the ambient centralizer in the Levi
should make the transported pair rational.

`LeviCoordinates.Corresponds.equiv` proves the passage from these three
properties to an equivalence between arbitrary transversals, with an
ambient rational conjugator at each index. Choose the ambient representative
of the image of each Levi representative. Reflection of conjugacy and
separation in the Levi give injectivity. For surjectivity lift a rational
orbit, use the Levi transversal to choose its representative and compose
the conjugators under $j$. Separation on the ambient side identifies the
resulting index. The construction also works for empty transversals.
