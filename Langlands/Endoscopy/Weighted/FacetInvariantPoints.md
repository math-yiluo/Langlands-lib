# Inertia and twisted Frobenius on the torus of invariant directions

Let $a$ be a homomorphism from the geometric scalar extension of a torus
$S$ over $k$ to the pinned torus of a split chart. Suppose its pullback
on chart characters is the scalar extension of a map $q$ to $X^*(S)$,
constant on tame orbits. The lemmas here compute the actions on this map
needed for `GeometricInvariantTorusStatement`.

For a geometric point $z$ of $S$, `imagePoint` is its image under $a$
after the base change identification. The value of the chart character
of $\chi$ on that image is the value of $q(\chi)$ on $z$, by functoriality
of evaluation and compatibility with scalar extension (`value_imagePoint`).
The chart characters separate points of the pinned split torus, even after
reindexing by the linear equivalence of a tame operator (`point_ext`).

In `actions` the inertia clause of standardness supplies a torus point
whose values on the translated characters are the original character
values. Because $q$ is invariant, these are also the values on the
translated characters at the original point, so inertia fixes the image.
For twisted Frobenius the same comparison has a Frobenius on the character
values. The characters $q(\chi)$ are defined over $k$, so this gives the
image of the ordinary Frobenius of $z$.

In `fixed`, smoothness of the split torus gives reducedness over the
algebraic closure. Since the ambient group is affine, agreement on rational
points over this algebraically closed field yields equality of morphisms.
Finally `factor` converts this equality into range containment on arbitrary
test schemes. The fixed subgroup for the roots of unity action is the
endomorphism fixed subgroup of the chosen generator. Its representability
thus gives a homomorphism to the full geometric fixed group.
