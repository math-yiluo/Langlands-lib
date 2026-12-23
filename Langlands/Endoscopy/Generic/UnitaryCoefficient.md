# The regular coefficient for a quasi-split unitary group

This is an intermediate local calculation for the generic packet argument
in AGIKMS, Theorem D.1.2 and Appendix D.3. It relates the regular term
of a character expansion to the Whittaker test, including the choice of
orbital measure needed to compare different groups.

## The expansion

`WhittakerExpansion` specifies a Lie algebra, a pairing, an exponential
chart, a Whittaker datum and a point \(X\) with orbital distribution
\(R\). It requires the Whittaker lattices for these data. For every
character family it also requires a germ at the identity, with square
homogeneity in the given dimension for the regular terms and in the
respective lower dimensions for the other terms. A continuous invariant
map has the specified nilpotent cone as its fiber over the value at zero.
`OrbitFiber` decomposes this fiber into orbits with quotient orbital
distributions. The regular terms also satisfy `Orbital` and
`InvariantOrbital`.

One of the regular terms has point \(X\) and distribution \(R\). Assuming
that each representation in the family has Whittaker multiplicity at most
one, the point is outside the supports of all other terms and its
coefficient is \(1\) for a representation admitting a nonzero Whittaker
functional and \(0\) otherwise. This assumption is on individual
representations. Uniqueness of a generic member of the family is a
separate question.

## Measures and the unitary point

`UnitaryCoefficientStatement` works over a nonarchimedean local field
\(F\) of characteristic zero with quadratic extension \(E\). In the
quasi-split unitary group of size \(n+1\), take an exponential chart at
zero and an additive Haar measure \(dY\) on the Lie algebra. A positive
rescaling of group Haar measure is right invariant and agrees with
\(dY\) on sufficiently small compact open sets in the chart, even after
conjugation. This rescaling precedes the choices of additive character
\(\psi\) and \(c\in F^\times\).

Use \(c\) times the half-trace form and `unitaryWhittaker` on the upper
unitriangular subgroup. The point \(X\) is the lower shift with unit
subdiagonal. There is a compact open additive subgroup \(L\) such that
for every linear parametrization \(C:F^J\to Y\) of the Lie centralizer
of \(X\) and every Haar measure \(db\) on the parameter space, the ratio
\[
 q=\frac{dY(L)}{db(C^{-1}L)}
\]
is nonzero. An orbit term at \(X\) with any prescribed weight has
`FrameMass` equal to \(q\). This means the compatible stabilizer measure
in the chart \(e\circ C\) is locally \(q\,db\). The orbital integral
itself is the distinguished distribution in `WhittakerExpansion` of
regular dimension \((n+1)n\). The weight is recorded separately from
this integral.
