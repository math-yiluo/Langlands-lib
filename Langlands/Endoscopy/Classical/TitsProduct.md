# The source cocharacter and products of actual lifts

`Langlands.Endoscopy.ClassicalTits.ProductStatement` gives the group calculation
of AGIKMS §1.7, Lemma 1.7.1, and Appendix A.6, p. 153, **conditional on the
geometric identifications below**. This isolates how the matrix identity of
`TitsMatrix` and the integral lattice calculation of `TitsLevi` enter the
construction. A model requires its own geometric verifications.

## Split coordinates

Fix fields $F\to K$ with $K$ of characteristic zero and a group $G$ with
a topology, as required by `GenericIntertwining.Parabolic`. A `Frame` specifies
matrix coordinates over $K$, a subgroup for the connected component and a bit
`both` for the use of both components in even orthogonal type. `A.Allows a`
requires even flip parity precisely in type D with `both` false.

For source data $L,D$, `A.Realizes L D F` requires faithful multiplicative
coordinates, a standard level $L$, and a realization of **each** element $x$
of `L.splitCenter` by a homomorphism $c:F^\times\to D.M$. `A.Represents D F x c`
requires the split matrix of $c(t)$ to be the diagonal cocharacter with
exponents $x$ evaluated at the image of $t$ in $K$. It also requires $c(t)$ to
be in the connected component and to commute with the connected Levi, and
$c(-1)$ to be central in all of $D.M$. The latter distinction matters, for
example, for a split residual $\mathrm O_2$, whose reflection acts by inversion
on its connected torus. `Frame.eval` chooses the homomorphism. Injectivity of
the coordinates makes its values unique.

For two parabolics, `A.Transport L M D E` requires an actual group element
with matrix $N(a)$ for every allowed based relative $a$. Conjugation must
carry the connected source Levi onto the connected target Levi, the element
must be in the connected component exactly when `outside` fails, and conjugation
must carry the full Levis onto each other exactly for `FullRelative`.
`Frame.lift` uses the latter condition to construct `GenericIntertwining.Lift D E`.
`Frame.read_lift` records its matrix. The two geometric predicates concern
single levels and ordered pairs respectively. Neither requires a product law
for representatives.

## Product and convention

Take standard levels $L,M,N$, a realization $h$ at the source and composable
relative actions $a,b$. The statement includes closure of the allowed full
range under composition. Given actual elements $g,f,j$ with the matrices of
$a,b,ba$, respectively, it asserts the existence of $x$ in the split central
lattice with
$$
x=\sum_{r>0,\ ar<0,\ b(a(r))>0} r,\qquad f g=j\,x(-1).
$$
Here $r$ ranges over absolute coroots. The sign value
$x(-1)$ is in the full source center and squares to one. This part only needs
the prescribed matrices, even if the elements transport just connected Levis.
The formula uses the source convention of A.6 for Langlands–Shelstad, Lemma 2.1.A.

For three `Lift` values with those matrices the final clause supplies a
`Correction`. Its `p` is an actual `GenericIntertwining.LiftProduct` and its
`x` has the specified sum. The convention of `LiftProduct` is $j=f g z$,
so `inv_eq` identifies $z^{-1}$ with $x(-1)$ and `square` asserts $z^2=1$.
For a full path, `product` specializes this clause to the three `Frame.lift`
values given the statement and the three pairwise transport verifications.
