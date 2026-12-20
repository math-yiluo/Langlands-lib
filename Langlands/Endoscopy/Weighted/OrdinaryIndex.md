# Matching ordinary classes on a common lattice

Use a common cocharacter lattice \(Y\) and the integral span \(L\) of
the Levi coroots. For a linear map \(q:Y\to V\), `IsOrdinaryIndex L q f`
says that \(f:C\to V\) is injective with image
\(V_{\rm tors}\cap q(L)\). This describes the neutral fibre of the
ordinary class labels of Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées*, §7.1, p. 1811.
The purpose of matching lifts is to specify the same ordinary label
as in the comparison of §7.3, p. 1812.

## Matching every lift

Suppose that \(g:C'\to W\) has the same property for \(r:Y\to W\)
and that \(q(x)=q(y)\) if and only if \(r(x)=r(y)\).
`IsOrdinaryIndex.equiv` gives a bijection \(a:C\simeq C'\) such that
for every \(c\in C\) and every \(y\in Y\),
\[
     q(y)=f(c) \quad\Longleftrightarrow\quad r(y)=g(a(c)).
\]
Indeed, choose a lift \(z\in L\) of \(f(c)\). Any nonzero integer
annihilating \(q(z)\) gives a relation between lifts of zero, so it
also annihilates \(r(z)\). The image criterion gives a class over
\(r(z)\). Equality of relations shows that the full sets of lifts
agree. Applying this construction in both directions gives inverse
maps by injectivity.

## Galois relations and geometric input

`cocharacterAction` writes a representation in the coordinates of
an integral lattice isomorphism. In `coinvariants_eq_iff_of_range`,
the two representations can have different acting groups. If the
ranges of their actions in these coordinates agree, the coinvariant
projections have the same equality relation on \(Y\). One inclusion
of ranges makes the second projection, transported to the first
representation, invariant under the first group. The proof descends
it to the first coinvariants and then reverses the roles.

`GeometricLie.isOrdinaryIndex` assumes `OrdinaryKernelStatement`.
If the geometric cocharacter chart takes the specified Levi coroots
onto the coroots of the centralizer torus in the Levi, the chart
identifies their integral spans. The asserted kernel description and
the proved injectivity of `ordinaryClass` then give the required
index for the actual rational classes. Equality of the Galois
action ranges and comparison of the orbital integrals are separate
inputs to an application across fields.
